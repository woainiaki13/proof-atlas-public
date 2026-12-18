import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCPoly3

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

namespace stage0010
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v15 : cmp u ⟨0,0,0,1,1,0,0,0⟩ ⟨0,2,0,0,0,2,0,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,64⟩ f.hu
      (mul (mul (raise 9 f.v1) (raise 5 f.v3)) (mul (raise 2 f.v8) (mul (raise 2 f.v10) (raise 5 f.v15)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B1 b (q^β) (q^i) L)
    (hc : β ≤ α) (_hk0 : 1*β ≤ i) (_hk1 : i ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.h3 d.v12 (by simpa only [min_eq_right hc] using d.common) bk.v18)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0010

namespace stage0021
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c4 : cmp u ⟨0,8,0,2,0,0,0,0⟩ ⟨0,0,0,0,3,0,0,10⟩ ∨
    cmp u ⟨0,0,0,2,1,0,0,0⟩ ⟨0,4,0,0,0,4,0,10⟩
  c5 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩ ∨
    cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩
  c6 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩
  c7 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,3⟩
  c28 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,2,5⟩
  c29 : cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩
  c30 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,1,1,5⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,2,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c4 with t1|t1
    · rcases f.c6 with t2|t2
      · exact PairBudget.finish 68 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 413 f.v1) (mul (raise 315 f.v7) (raise 1407 f.v10))) (mul (mul (raise 454 f.v15) (raise 63 t0)) (mul (raise 184 t1) (raise 25 t2)))) (by decide) rfl
      · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 78 f.v1) (raise 65 f.v7)) (mul (raise 277 f.v10) (raise 5 f.v12))) (mul (mul (raise 89 f.v15) (raise 13 t0)) (mul (raise 34 t1) (raise 5 t2)))) (by decide) rfl
    · rcases f.c7 with t3|t3
      · rcases f.c6 with t4|t4
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,13⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 2 f.v9) (raise 3 f.v10))) (mul (mul (raise 4 f.v12) t1) (mul (raise 4 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,57⟩ f.hu
              (mul (mul (raise 18 f.v1) (mul (raise 3 f.v9) (raise 15 f.v10))) (mul (mul (raise 14 f.v12) (raise 5 t1)) (mul (raise 13 t3) t4))) (by decide) rfl
      · rcases f.c29 with t4|t4
        · rcases f.c5 with t5|t5
          · exact PairBudget.finish 1 ⟨1,0,0,0,0,0,0,19⟩ f.hu
                (mul (mul (raise 7 f.v1) (mul (raise 5 f.v12) (raise 2 f.v15))) (mul f.c28 (mul (raise 5 t4) (raise 3 t5)))) (by decide) rfl
          · rcases f.c30 with t6|t6
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,17⟩ f.hu
                  (mul (mul (raise 7 f.v1) (mul (raise 5 f.v12) (raise 2 f.c28))) (mul (raise 3 t4) (mul t5 t6))) (by decide) rfl
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,46⟩ f.hu
                  (mul (mul (raise 21 f.v1) (mul (raise 16 f.v12) (raise 2 f.v15))) (mul (mul (raise 6 f.c28) (raise 12 t4)) (mul (raise 3 t5) (raise 2 t6)))) (by decide) rfl
        · rcases f.c6 with t5|t5
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,2⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 23 f.v12) (raise 9 f.v15))) (mul (mul t1 (raise 4 t3)) (mul (raise 23 t4) (raise 7 t5)))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,62⟩ f.hu
                (mul (mul (raise 4 f.v0) (mul (raise 20 f.v1) (raise 16 f.v12))) (mul (mul (raise 3 t1) (raise 8 t3)) (mul (raise 11 t4) (raise 5 t5)))) (by decide) rfl
  · rcases f.c4 with t1|t1
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,13,0,0⟩ f.hu
          (mul (mul (raise 39 f.v1) (mul (raise 22 f.v7) (raise 148 f.v10))) (mul (raise 50 f.v15) (mul (raise 5 t0) (raise 18 t1)))) (by decide) rfl
    · rcases f.c30 with t2|t2
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,7⟩ f.hu
            (mul (mul (raise 7 f.v1) f.v8) (mul (raise 6 f.v10) (mul (raise 5 f.v12) (raise 5 t2)))) (by decide) rfl
      · rcases f.c6 with t3|t3
        · rcases f.c29 with t4|t4
          · exact PairBudget.finish 3 ⟨0,3,0,0,0,0,0,0⟩ f.hu
                (mul (mul (raise 21 f.v1) (mul (raise 5 f.v10) (raise 26 f.v12))) (mul (raise 13 t2) (mul (raise 7 t3) (raise 8 t4)))) (by decide) rfl
          · exact PairBudget.finish 12 ⟨0,0,0,0,0,0,11,0⟩ f.hu
                (mul (mul f.v0 (mul (raise 84 f.v1) f.v7)) (mul (mul (raise 113 f.v12) (raise 30 t2)) (mul (raise 59 t3) (raise 42 t4)))) (by decide) rfl
        · exact PairBudget.finish 48 ⟨215,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 206 f.v1) (mul (raise 21 f.v10) (raise 269 f.v12))) (mul (mul (raise 65 t0) (raise 60 t1)) (mul (raise 26 t2) (raise 217 t3)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) (_hj0 : 1*β ≤ α) (_hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u5 : (q^β) ≤ T*2 ∨
      (q^β) ≤ a*L*2 := by
    have hu := bc_00_0 d.d hr hc d.ht d.h1
    have he : min (i) (β) = β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u6 : a*(q^i) ≤ b^3*L*2^3 ∨
      a*(q^i) ≤ a*b*T*2^3 := by
    have hu := bc_00_1 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u7 : (q^α) ≤ T*2^3 ∨
      (q^α) ≤ b*L*2^3 := by
    have hu := bc_00_2 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u28 : a*(q^i) ≤ b^2*T^2*2^5 := by
    have hu := bc_00_23 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u29 : a*(q^β)^2 ≤ b^2*L*2^3 ∨
      a*(q^β)^2 ≤ a*b*T*2^3 := by
    have hu := bc_00_24 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*2) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u30 : a*(q^i) ≤ b^2*L*T*2^5 ∨
      a*(q^i) ≤ a*b*T^2*2^5 := by
    have hu := bc_00_25 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.hl d.v12 (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_right hc] using d.common) d.size bk.v14 d.small bk.c22 u5 u6 u7 u28 u29 u30)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0021

namespace stage0022
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  v22 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,0⟩ f.hu
        (mul (mul (raise 15 f.v1) (mul (raise 3 f.v3) (raise 3 f.v8))) (mul (raise 14 f.v15) (mul (raise 18 f.v22) (raise 7 t0)))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,87⟩ f.hu
        (mul (mul (raise 24 f.v1) (raise 2 f.v8)) (mul (raise 12 f.v15) (mul (raise 17 f.v22) (raise 7 t0)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (_hc : β ≤ α) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) (hj0 : 2*β ≤ α) (_hj1 : α ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.h3 d.v12 bk.v14 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0022

namespace stage0023
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  v22 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,113⟩ f.hu
      (mul (mul (raise 4 f.v0) (raise 11 f.v1)) (mul (raise 11 f.v3) (mul (raise 7 f.v15) (raise 8 f.v22)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (_hc : β ≤ α) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) (hj0 : 3*β ≤ α) (_hj1 : α ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 bk.v14 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0))
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0023

namespace stage0024
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v15 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  v22 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,105⟩ f.hu
      (mul (mul (raise 4 f.v0) (raise 11 f.v1)) (mul (raise 7 f.v3) (mul (raise 3 f.v15) (raise 4 f.v22)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B2 b (q^β) (q^i) L)
    (_hc : β ≤ α) (_hk0 : 2*β ≤ i) (_hk1 : i ≤ 3*β) (hj0 : 4*β ≤ α) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 bk.v14 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0))
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0024

namespace stage0031
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c5 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩ ∨
    cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩
  c6 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,1⟩ ∨
    cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,0,0,0,0,1,0,1⟩
  c7 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,3⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,3⟩
  c8 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,3⟩
  c11 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩
  c14 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,3,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨4,0,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨4,1,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨4,0,0,0,0,0,1,5⟩ ∨
    cmp u ⟨1,0,2,1,0,0,0,0⟩ ⟨4,1,0,0,0,1,0,5⟩
  c15 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩
  c23 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩
  c24 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨2,2,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨4,1,0,0,0,0,1,6⟩
  c25 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,1,1,7⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,2,0,0,0,2,0,7⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,0,0,2,7⟩
  c26 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩
  c31 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,5⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t3 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4
  · rcases f.c24 with t5|t5|t5
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
          (mul (mul (raise 6 f.v1) (raise 4 f.v9)) (mul (raise 5 f.v12) (mul (raise 5 t2) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t4) t5))) (by decide) rfl
    · rcases f.c23 with t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t2))) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨1,0,0,0,0,8,0,69⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 9 f.v12)) (mul (raise 6 t2) (mul (raise 7 t4) (raise 3 t6)))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,23⟩ f.hu
        (mul (mul (raise 11 f.v1) (mul (raise 9 f.v12) f.v19)) (mul (raise 3 t2) (mul (raise 4 t3) (raise 6 t4)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t3 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4
  · rcases f.c24 with t5|t5|t5
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
          (mul (mul (raise 6 f.v1) (raise 4 f.v9)) (mul (raise 5 f.v12) (mul (raise 5 t2) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t4) t5))) (by decide) rfl
    · rcases f.c23 with t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t2))) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨1,0,0,0,0,8,0,69⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 9 f.v12)) (mul (raise 6 t2) (mul (raise 7 t4) (raise 3 t6)))) (by decide) rfl
  · rcases f.c23 with t5|t5
    · exact PairBudget.finish 9 ⟨5,0,0,0,0,32,0,151⟩ f.hu
          (mul (mul (raise 43 f.v1) (raise 31 f.v12)) (mul (raise 10 t3) (mul (raise 21 t4) (raise 13 t5)))) (by decide) rfl
    · rcases f.c26 with t6|t6|t6|t6
      · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 116 f.v1) (raise 163 f.v7)) (mul (raise 196 f.v10) (raise 210 f.v12))) (mul (mul (raise 61 t3) (raise 7 t4)) (mul (raise 142 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 17 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 51 f.v1) (mul (raise 78 f.v7) (raise 98 f.v10))) (mul (mul (raise 98 f.v12) (raise 34 t3)) (mul (raise 64 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 46 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 152 f.v1) (raise 223 f.v7)) (mul (raise 280 f.v10) (raise 287 f.v12))) (mul (mul (raise 78 t3) (raise 14 t4)) (mul (raise 195 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 87 f.v1) (raise 138 f.v7)) (mul (raise 182 f.v10) (raise 175 f.v12))) (mul (mul (raise 51 t3) (raise 7 t4)) (mul (raise 117 t5) (raise 7 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step2 (f : Facts u)
    (t1 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (t2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t3 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4
  · rcases f.c24 with t5|t5|t5
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,21⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul t1 (mul (raise 2 t2) t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t4) t5))) (by decide) rfl
    · rcases f.c23 with t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t2))) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 8 t2))) (mul (raise 9 t4) (mul t5 (raise 2 t6)))) (by decide) rfl
  · rcases f.c23 with t5|t5
    · exact PairBudget.finish 98 ⟨55,0,0,0,0,239,0,0⟩ f.hu
          (mul (mul (raise 468 f.v1) (mul (raise 666 f.v12) (raise 328 f.v19))) (mul (raise 109 t3) (mul (raise 666 t4) (raise 142 t5)))) (by decide) rfl
    · rcases f.c26 with t6|t6|t6|t6
      · exact PairBudget.finish 120 ⟨3,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 434 f.v1) (mul (raise 357 f.v7) (raise 692 f.v12))) (mul (mul (raise 203 t3) (raise 240 t4)) (mul (raise 452 t5) (raise 40 t6)))) (by decide) rfl
      · rcases f.c15 with t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 545 f.v1) (raise 260 f.v7)) (mul (raise 986 f.v12) (raise 636 f.v19))) (mul (mul (raise 326 t3) (raise 986 t4)) (mul (raise 261 t6) (raise 8 t7)))) (by decide) rfl
        · exact PairBudget.finish 55 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 173 f.v1) (raise 84 f.v7)) (mul (raise 314 f.v12) (raise 200 f.v19))) (mul (mul (raise 106 t3) (raise 310 t4)) (mul (raise 85 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 91 f.v1) (raise 44 f.v7)) (mul (raise 166 f.v12) (raise 106 f.v19))) (mul (mul (raise 56 t3) (raise 166 t4)) (mul (raise 43 t6) (raise 2 t7)))) (by decide) rfl
        · exact PairBudget.finish 137 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 427 f.v1) (raise 204 f.v7)) (mul (raise 782 f.v12) (raise 508 f.v19))) (mul (mul (raise 258 t3) (raise 782 t4)) (mul (raise 215 t6) (raise 8 t7)))) (by decide) rfl
        · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 57 f.v1) (raise 28 f.v7)) (mul (raise 106 f.v12) (raise 68 f.v19))) (mul (mul (raise 36 t3) (raise 104 t4)) (mul (raise 31 t6) (raise 2 t7)))) (by decide) rfl
        · exact PairBudget.finish 41 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 123 f.v1) (raise 60 f.v7)) (mul (raise 230 f.v12) (raise 148 f.v19))) (mul (mul (raise 78 t3) (raise 230 t4)) (mul (raise 63 t6) (raise 4 t7)))) (by decide) rfl
      · exact PairBudget.finish 25 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 93 f.v1) (raise 25 f.v2)) (mul (raise 84 f.v7) (raise 155 f.v12))) (mul (mul (raise 32 t3) (raise 50 t4)) (mul (raise 105 t5) (raise 9 t6)))) (by decide) rfl
      · exact PairBudget.finish 31 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 93 f.v1) (raise 31 f.v2)) (mul (raise 93 f.v7) (raise 176 f.v12))) (mul (mul (raise 44 t3) (raise 62 t4)) (mul (raise 114 t5) (raise 18 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step3 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t1 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t2|t2
  · rcases f.c8 with t3|t3
    · rcases f.c24 with t4|t4|t4
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,14,0,132⟩ f.hu
            (mul (mul (raise 28 f.v1) (mul (raise 7 f.v12) (raise 2 t1))) (mul (raise 6 t2) (mul (raise 7 t3) (raise 5 t4)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t3) t4))) (by decide) rfl
      · rcases f.c23 with t5|t5
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul t4 t5))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
              (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 9 t2))) (mul (raise 8 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
    · rcases f.c24 with t4|t4|t4
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,7,0,100⟩ f.hu
            (mul (mul (raise 21 f.v1) (raise 3 t1)) (mul (raise 2 t2) (mul (raise 7 t3) (raise 4 t4)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,44⟩ f.hu
            (mul (mul (raise 9 f.v1) (mul (raise 2 f.v12) t1)) (mul (raise 2 t2) (mul (raise 5 t3) (raise 2 t4)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,36⟩ f.hu
            (mul (mul (raise 7 f.v1) (mul (raise 2 f.v12) t1)) (mul (raise 2 t2) (mul (raise 7 t3) (raise 2 t4)))) (by decide) rfl
  · rcases f.c11 with t3|t3|t3|t3
    · exact PairBudget.finish 9 ⟨2,18,0,0,0,45,0,0⟩ f.hu
          (mul (mul (raise 63 f.v1) (raise 9 f.v2)) (mul (raise 56 f.v12) (mul (raise 18 t2) (raise 38 t3)))) (by decide) rfl
    · exact PairBudget.finish 10 ⟨0,0,0,0,0,17,0,0⟩ f.hu
          (mul (mul (raise 64 f.v1) (mul (raise 13 f.v7) (raise 72 f.v12))) (mul (mul (raise 38 f.v19) (raise 6 t0)) (mul (raise 72 t2) (raise 20 t3)))) (by decide) rfl
    · rcases f.c23 with t4|t4
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,21⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul f.v10 (raise 3 f.v12))) (mul (raise 2 t2) (mul t3 t4))) (by decide) rfl
      · rcases f.c26 with t5|t5|t5|t5
        · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 116 f.v1) (raise 163 f.v7)) (mul (raise 196 f.v10) (raise 210 f.v12))) (mul (mul (raise 7 t2) (raise 61 t3)) (mul (raise 142 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 17 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 51 f.v1) (mul (raise 78 f.v7) (raise 98 f.v10))) (mul (mul (raise 98 f.v12) (raise 34 t3)) (mul (raise 64 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 46 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 152 f.v1) (raise 223 f.v7)) (mul (raise 280 f.v10) (raise 287 f.v12))) (mul (mul (raise 14 t2) (raise 78 t3)) (mul (raise 195 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 87 f.v1) (raise 138 f.v7)) (mul (raise 182 f.v10) (raise 175 f.v12))) (mul (mul (raise 7 t2) (raise 51 t3)) (mul (raise 117 t4) (raise 7 t5)))) (by decide) rfl
    · rcases f.c23 with t4|t4
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,11⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 5 f.v12) (raise 2 f.v19))) (mul (raise 5 t2) (mul t3 t4))) (by decide) rfl
      · rcases f.c26 with t5|t5|t5|t5
        · exact PairBudget.finish 120 ⟨3,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 434 f.v1) (mul (raise 357 f.v7) (raise 692 f.v12))) (mul (mul (raise 240 t2) (raise 203 t3)) (mul (raise 452 t4) (raise 40 t5)))) (by decide) rfl
        · rcases f.c15 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 545 f.v1) (raise 260 f.v7)) (mul (raise 986 f.v12) (raise 636 f.v19))) (mul (mul (raise 986 t2) (raise 326 t3)) (mul (raise 261 t5) (raise 8 t6)))) (by decide) rfl
          · exact PairBudget.finish 55 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 173 f.v1) (raise 84 f.v7)) (mul (raise 314 f.v12) (raise 200 f.v19))) (mul (mul (raise 310 t2) (raise 106 t3)) (mul (raise 85 t5) (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 91 f.v1) (raise 44 f.v7)) (mul (raise 166 f.v12) (raise 106 f.v19))) (mul (mul (raise 166 t2) (raise 56 t3)) (mul (raise 43 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 137 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 427 f.v1) (raise 204 f.v7)) (mul (raise 782 f.v12) (raise 508 f.v19))) (mul (mul (raise 782 t2) (raise 258 t3)) (mul (raise 215 t5) (raise 8 t6)))) (by decide) rfl
          · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 57 f.v1) (raise 28 f.v7)) (mul (raise 106 f.v12) (raise 68 f.v19))) (mul (mul (raise 104 t2) (raise 36 t3)) (mul (raise 31 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 41 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 123 f.v1) (raise 60 f.v7)) (mul (raise 230 f.v12) (raise 148 f.v19))) (mul (mul (raise 230 t2) (raise 78 t3)) (mul (raise 63 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 25 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 93 f.v1) (raise 25 f.v2)) (mul (raise 84 f.v7) (raise 155 f.v12))) (mul (mul (raise 50 t2) (raise 32 t3)) (mul (raise 105 t4) (raise 9 t5)))) (by decide) rfl
        · exact PairBudget.finish 31 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 93 f.v1) (raise 31 f.v2)) (mul (raise 93 f.v7) (raise 176 f.v12))) (mul (mul (raise 62 t2) (raise 44 t3)) (mul (raise 114 t4) (raise 18 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step4 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t1 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c8 with t2|t2
  · rcases f.c11 with t3|t3|t3|t3
    · exact PairBudget.finish 94 ⟨0,0,0,123,0,86,0,0⟩ f.hu
          (mul (mul (raise 598 f.v1) (mul (raise 358 f.v12) (raise 13 t0))) (mul (raise 128 t1) (mul (raise 47 t2) (raise 311 t3)))) (by decide) rfl
    · exact step0 f t2 t3
    · exact step1 f t2 t3
    · exact step2 f t1 t2 t3
  · rcases f.c31 with t3|t3
    · rcases f.c24 with t4|t4|t4
      · rcases f.c25 with t5|t5|t5
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,100⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 9 f.v12) (raise 6 t2))) (mul (raise 7 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
        · rcases f.c6 with t6|t6
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,24⟩ f.hu
                (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) (raise 2 t2))) (mul t3 (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
                (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t2) (mul (raise 2 t3) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) (raise 2 t2))) (mul t3 (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,20⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t3) t4))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 3 t2) (mul (raise 2 t3) t4))) (by decide) rfl
    · rcases f.c25 with t4|t4|t4
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,137⟩ f.hu
            (mul (mul (raise 27 f.v1) (mul (raise 8 f.v12) f.v14)) (mul (mul (raise 3 t1) (raise 15 t2)) (mul t3 (raise 6 t4)))) (by decide) rfl
      · rcases f.c7 with t5|t5
        · rcases f.c14 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,19⟩ f.hu
                (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) (raise 2 t2))) (mul t3 (mul t4 t6))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,79⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 9 f.v12) (raise 11 t2))) (mul (mul (raise 4 t3) (raise 4 t4)) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,128⟩ f.hu
                (mul (mul (raise 27 f.v1) (mul (raise 18 f.v12) (raise 22 t2))) (mul (mul (raise 9 t3) (raise 3 t4)) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
          · rcases f.c6 with t7|t7
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,68⟩ f.hu
                  (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 5 t2))) (mul (raise 5 t4) (mul t6 (raise 5 t7)))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
                  (mul (mul (raise 3 f.v1) (raise 2 f.v12)) (mul (raise 2 t6) (raise 5 t7))) (by decide) rfl
          · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,260⟩ f.hu
                (mul (mul (raise 53 f.v1) (mul (raise 26 f.v12) (raise 30 t2))) (mul (mul (raise 11 t3) (raise 17 t4)) (mul t5 (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,18⟩ f.hu
                (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) (raise 2 t2))) (mul t3 (mul t4 t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,1,0,130⟩ f.hu
              (mul (mul (raise 27 f.v1) (mul (raise 12 f.v12) (raise 15 t2))) (mul (raise 5 t3) (mul (raise 7 t4) (raise 2 t5)))) (by decide) rfl
      · rcases f.c7 with t5|t5
        · rcases f.c24 with t6|t6|t6
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,45⟩ f.hu
                (mul (mul (raise 13 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 8 t2) (mul (raise 4 t4) (raise 3 t6)))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,58⟩ f.hu
                (mul (mul (raise 15 f.v1) (mul (raise 10 f.v12) (raise 2 t1))) (mul (mul (raise 13 t2) (raise 3 t4)) (mul t5 (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,12⟩ f.hu
                (mul (mul (raise 3 f.v1) (mul (raise 3 f.v12) (raise 4 t2))) (mul t4 (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,72⟩ f.hu
              (mul (mul (raise 13 f.v1) (mul (raise 4 f.v12) (raise 2 t1))) (mul (raise 8 t2) (mul t4 (raise 2 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step5 (f : Facts u)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,5⟩)
    (t3 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c8 with t4|t4
  · rcases f.c7 with t5|t5
    · rcases f.c24 with t6|t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,24⟩ f.hu
            (mul (mul (raise 6 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul t4 t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · rcases f.c23 with t7|t7
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t4))) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
              (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 8 t4))) (mul (raise 9 t5) (mul t6 (raise 2 t7)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,0⟩ f.hu
          (mul (mul (raise 6 f.v0) (mul (raise 14 f.v1) (raise 5 f.v7))) (mul (mul (raise 18 f.v12) (raise 10 f.v19)) (mul (raise 4 t3) (raise 18 t5)))) (by decide) rfl
  · rcases f.c24 with t5|t5|t5
    · rcases f.c25 with t6|t6|t6
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,100⟩ f.hu
            (mul (mul (raise 22 f.v1) (mul (raise 9 f.v12) (raise 7 t2))) (mul (raise 6 t4) (mul t5 (raise 2 t6)))) (by decide) rfl
      · rcases f.c6 with t7|t7
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,24⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t4) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
              (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t2) (mul (raise 2 t4) t7))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t2)) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,20⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 3 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step6 (f : Facts u)
    (t1 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,5⟩)
    (t3 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4
  · rcases f.c8 with t5|t5
    · rcases f.c24 with t6|t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
            (mul (mul (raise 6 f.v1) (raise 4 f.v9)) (mul (raise 5 f.v12) (mul (raise 5 t5) (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · rcases f.c23 with t7|t7
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 2 t4))) (mul (raise 3 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨1,0,0,0,0,8,0,69⟩ f.hu
              (mul (mul (raise 15 f.v1) (raise 9 f.v12)) (mul (raise 7 t4) (mul (raise 6 t5) (raise 3 t7)))) (by decide) rfl
    · rcases f.c24 with t6|t6|t6
      · rcases f.c25 with t7|t7|t7
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,100⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 9 f.v12) (raise 7 t2))) (mul (raise 6 t5) (mul t6 (raise 2 t7)))) (by decide) rfl
        · rcases f.c6 with t8|t8
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,24⟩ f.hu
                (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t5) (mul t7 t8))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
                (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t2) (mul (raise 2 t5) t8))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t2)) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,20⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 3 t5) t6))) (by decide) rfl
  · rcases f.c23 with t5|t5
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,60⟩ f.hu
          (mul (mul (raise 15 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 3 t3) (mul (raise 5 t4) (raise 3 t5)))) (by decide) rfl
    · rcases f.c26 with t6|t6|t6|t6
      · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 116 f.v1) (raise 163 f.v7)) (mul (raise 196 f.v10) (raise 210 f.v12))) (mul (mul (raise 61 t3) (raise 7 t4)) (mul (raise 142 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 17 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 51 f.v1) (mul (raise 78 f.v7) (raise 98 f.v10))) (mul (mul (raise 98 f.v12) (raise 34 t3)) (mul (raise 64 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 46 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 152 f.v1) (raise 223 f.v7)) (mul (raise 280 f.v10) (raise 287 f.v12))) (mul (mul (raise 78 t3) (raise 14 t4)) (mul (raise 195 t5) (raise 7 t6)))) (by decide) rfl
      · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 87 f.v1) (raise 138 f.v7)) (mul (raise 182 f.v10) (raise 175 f.v12))) (mul (mul (raise 51 t3) (raise 7 t4)) (mul (raise 117 t5) (raise 7 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step7 (f : Facts u)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,5⟩)
    (t3 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t4|t4
  · rcases f.c8 with t5|t5
    · rcases f.c24 with t6|t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,24⟩ f.hu
            (mul (mul (raise 6 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · rcases f.c23 with t7|t7
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 2 t4))) (mul (raise 3 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
              (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 9 t4))) (mul (raise 8 t5) (mul t6 (raise 2 t7)))) (by decide) rfl
    · rcases f.c24 with t6|t6|t6
      · rcases f.c25 with t7|t7|t7
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,100⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 9 f.v12) (raise 7 t2))) (mul (raise 6 t5) (mul t6 (raise 2 t7)))) (by decide) rfl
        · rcases f.c6 with t8|t8
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,24⟩ f.hu
                (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t5) (mul t7 t8))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
                (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 2 t2) (mul (raise 2 t5) t8))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,18⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t2)) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,20⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,16⟩ f.hu
            (mul (mul (raise 4 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 3 t5) t6))) (by decide) rfl
  · rcases f.c23 with t5|t5
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,11⟩ f.hu
          (mul (mul (raise 5 f.v1) (mul (raise 5 f.v12) (raise 2 f.v19))) (mul t3 (mul (raise 5 t4) t5))) (by decide) rfl
    · rcases f.c26 with t6|t6|t6|t6
      · exact PairBudget.finish 36 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 130 f.v1) (raise 108 f.v7)) (mul (raise 3 f.v10) (raise 208 f.v12))) (mul (mul (raise 61 t3) (raise 72 t4)) (mul (raise 136 t5) (raise 11 t6)))) (by decide) rfl
      · rcases f.c15 with t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 545 f.v1) (raise 260 f.v7)) (mul (raise 986 f.v12) (raise 636 f.v19))) (mul (mul (raise 326 t3) (raise 986 t4)) (mul (raise 261 t6) (raise 8 t7)))) (by decide) rfl
        · exact PairBudget.finish 55 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 173 f.v1) (raise 84 f.v7)) (mul (raise 314 f.v12) (raise 200 f.v19))) (mul (mul (raise 106 t3) (raise 310 t4)) (mul (raise 85 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 91 f.v1) (raise 44 f.v7)) (mul (raise 166 f.v12) (raise 106 f.v19))) (mul (mul (raise 56 t3) (raise 166 t4)) (mul (raise 43 t6) (raise 2 t7)))) (by decide) rfl
        · exact PairBudget.finish 137 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 427 f.v1) (raise 204 f.v7)) (mul (raise 782 f.v12) (raise 508 f.v19))) (mul (mul (raise 258 t3) (raise 782 t4)) (mul (raise 215 t6) (raise 8 t7)))) (by decide) rfl
        · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 57 f.v1) (raise 28 f.v7)) (mul (raise 106 f.v12) (raise 68 f.v19))) (mul (mul (raise 36 t3) (raise 104 t4)) (mul (raise 31 t6) (raise 2 t7)))) (by decide) rfl
        · exact PairBudget.finish 41 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 123 f.v1) (raise 60 f.v7)) (mul (raise 230 f.v12) (raise 148 f.v19))) (mul (mul (raise 78 t3) (raise 230 t4)) (mul (raise 63 t6) (raise 4 t7)))) (by decide) rfl
      · exact PairBudget.finish 50 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 172 f.v1) (raise 161 f.v7)) (mul (raise 50 f.v10) (raise 295 f.v12))) (mul (mul (raise 78 t3) (raise 100 t4)) (mul (raise 195 t5) (raise 11 t6)))) (by decide) rfl
      · exact PairBudget.finish 31 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 93 f.v1) (raise 93 f.v7)) (mul (raise 31 f.v10) (raise 173 f.v12))) (mul (mul (raise 51 t3) (raise 62 t4)) (mul (raise 111 t5) (raise 11 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step8 (f : Facts u)
    (t3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t4 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t5|t5
  · rcases f.c24 with t6|t6|t6
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
          (mul (mul (raise 6 f.v1) (raise 4 f.v9)) (mul (raise 5 f.v12) (mul (raise 5 t3) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · rcases f.c23 with t7|t7
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t3))) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨1,0,0,0,0,8,0,69⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 9 f.v12)) (mul (raise 6 t3) (mul (raise 7 t5) (raise 3 t7)))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,23⟩ f.hu
        (mul (mul (raise 11 f.v1) (mul (raise 9 f.v12) f.v19)) (mul (raise 3 t3) (mul (raise 4 t4) (raise 6 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step9 (f : Facts u)
    (t3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t4 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t5|t5
  · rcases f.c24 with t6|t6|t6
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
          (mul (mul (raise 6 f.v1) (raise 4 f.v9)) (mul (raise 5 f.v12) (mul (raise 5 t3) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · rcases f.c23 with t7|t7
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t3))) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨1,0,0,0,0,8,0,69⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 9 f.v12)) (mul (raise 6 t3) (mul (raise 7 t5) (raise 3 t7)))) (by decide) rfl
  · rcases f.c23 with t6|t6
    · exact PairBudget.finish 9 ⟨5,0,0,0,0,32,0,151⟩ f.hu
          (mul (mul (raise 43 f.v1) (raise 31 f.v12)) (mul (raise 10 t4) (mul (raise 21 t5) (raise 13 t6)))) (by decide) rfl
    · rcases f.c26 with t7|t7|t7|t7
      · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 116 f.v1) (raise 163 f.v7)) (mul (raise 196 f.v10) (raise 210 f.v12))) (mul (mul (raise 61 t4) (raise 7 t5)) (mul (raise 142 t6) (raise 7 t7)))) (by decide) rfl
      · exact PairBudget.finish 17 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 51 f.v1) (mul (raise 78 f.v7) (raise 98 f.v10))) (mul (mul (raise 98 f.v12) (raise 34 t4)) (mul (raise 64 t6) (raise 7 t7)))) (by decide) rfl
      · exact PairBudget.finish 46 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 152 f.v1) (raise 223 f.v7)) (mul (raise 280 f.v10) (raise 287 f.v12))) (mul (mul (raise 78 t4) (raise 14 t5)) (mul (raise 195 t6) (raise 7 t7)))) (by decide) rfl
      · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 87 f.v1) (raise 138 f.v7)) (mul (raise 182 f.v10) (raise 175 f.v12))) (mul (mul (raise 51 t4) (raise 7 t5)) (mul (raise 117 t6) (raise 7 t7)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step10 (f : Facts u)
    (t1 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩)
    (t3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩)
    (t4 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t5|t5
  · rcases f.c24 with t6|t6|t6
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,21⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul t1 (mul (raise 2 t3) t6))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
          (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · rcases f.c23 with t7|t7
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 3 t3))) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 8 t3))) (mul (raise 9 t5) (mul t6 (raise 2 t7)))) (by decide) rfl
  · rcases f.c23 with t6|t6
    · exact PairBudget.finish 98 ⟨55,0,0,0,0,239,0,0⟩ f.hu
          (mul (mul (raise 468 f.v1) (mul (raise 666 f.v12) (raise 328 f.v19))) (mul (raise 109 t4) (mul (raise 666 t5) (raise 142 t6)))) (by decide) rfl
    · rcases f.c26 with t7|t7|t7|t7
      · exact PairBudget.finish 120 ⟨3,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 434 f.v1) (mul (raise 357 f.v7) (raise 692 f.v12))) (mul (mul (raise 203 t4) (raise 240 t5)) (mul (raise 452 t6) (raise 40 t7)))) (by decide) rfl
      · rcases f.c15 with t8|t8|t8|t8|t8|t8
        · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 545 f.v1) (raise 260 f.v7)) (mul (raise 986 f.v12) (raise 636 f.v19))) (mul (mul (raise 326 t4) (raise 986 t5)) (mul (raise 261 t7) (raise 8 t8)))) (by decide) rfl
        · exact PairBudget.finish 55 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 173 f.v1) (raise 84 f.v7)) (mul (raise 314 f.v12) (raise 200 f.v19))) (mul (mul (raise 106 t4) (raise 310 t5)) (mul (raise 85 t7) (raise 4 t8)))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 91 f.v1) (raise 44 f.v7)) (mul (raise 166 f.v12) (raise 106 f.v19))) (mul (mul (raise 56 t4) (raise 166 t5)) (mul (raise 43 t7) (raise 2 t8)))) (by decide) rfl
        · exact PairBudget.finish 137 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 427 f.v1) (raise 204 f.v7)) (mul (raise 782 f.v12) (raise 508 f.v19))) (mul (mul (raise 258 t4) (raise 782 t5)) (mul (raise 215 t7) (raise 8 t8)))) (by decide) rfl
        · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 57 f.v1) (raise 28 f.v7)) (mul (raise 106 f.v12) (raise 68 f.v19))) (mul (mul (raise 36 t4) (raise 104 t5)) (mul (raise 31 t7) (raise 2 t8)))) (by decide) rfl
        · exact PairBudget.finish 41 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 123 f.v1) (raise 60 f.v7)) (mul (raise 230 f.v12) (raise 148 f.v19))) (mul (mul (raise 78 t4) (raise 230 t5)) (mul (raise 63 t7) (raise 4 t8)))) (by decide) rfl
      · exact PairBudget.finish 25 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 93 f.v1) (raise 25 f.v2)) (mul (raise 84 f.v7) (raise 155 f.v12))) (mul (mul (raise 32 t4) (raise 50 t5)) (mul (raise 105 t6) (raise 9 t7)))) (by decide) rfl
      · exact PairBudget.finish 31 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (mul (raise 93 f.v1) (raise 31 f.v2)) (mul (raise 93 f.v7) (raise 176 f.v12))) (mul (mul (raise 44 t4) (raise 62 t5)) (mul (raise 114 t6) (raise 18 t7)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step11 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t1 : cmp u ⟨0,7,0,6,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c7 with t2|t2
  · rcases f.c8 with t3|t3
    · rcases f.c24 with t4|t4|t4
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,14,0,132⟩ f.hu
            (mul (mul (raise 28 f.v1) (mul (raise 7 f.v12) (raise 2 t1))) (mul (raise 6 t2) (mul (raise 7 t3) (raise 5 t4)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,24⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul (raise 2 t2) (mul (raise 2 t3) t4))) (by decide) rfl
      · rcases f.c23 with t5|t5
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,13⟩ f.hu
              (mul (mul (raise 4 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul t4 t5))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,100⟩ f.hu
              (mul (mul (raise 20 f.v1) (mul (raise 11 f.v12) (raise 9 t2))) (mul (raise 8 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
    · rcases f.c24 with t4|t4|t4
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,7,0,100⟩ f.hu
            (mul (mul (raise 21 f.v1) (raise 3 t1)) (mul (raise 2 t2) (mul (raise 7 t3) (raise 4 t4)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,44⟩ f.hu
            (mul (mul (raise 9 f.v1) (mul (raise 2 f.v12) t1)) (mul (raise 2 t2) (mul (raise 5 t3) (raise 2 t4)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,1,0,36⟩ f.hu
            (mul (mul (raise 7 f.v1) (mul (raise 2 f.v12) t1)) (mul (raise 2 t2) (mul (raise 7 t3) (raise 2 t4)))) (by decide) rfl
  · rcases f.c11 with t3|t3|t3|t3
    · exact PairBudget.finish 9 ⟨2,18,0,0,0,45,0,0⟩ f.hu
          (mul (mul (raise 63 f.v1) (raise 9 f.v2)) (mul (raise 56 f.v12) (mul (raise 18 t2) (raise 38 t3)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,20,0,0⟩ f.hu
          (mul (mul (raise 43 f.v1) (mul f.v7 (raise 48 f.v12))) (mul (mul (raise 26 f.v19) (raise 3 t0)) (mul (raise 48 t2) (raise 14 t3)))) (by decide) rfl
    · rcases f.c23 with t4|t4
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,21⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul f.v10 (raise 3 f.v12))) (mul (raise 2 t2) (mul t3 t4))) (by decide) rfl
      · rcases f.c26 with t5|t5|t5|t5
        · exact PairBudget.finish 34 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 116 f.v1) (raise 163 f.v7)) (mul (raise 196 f.v10) (raise 210 f.v12))) (mul (mul (raise 7 t2) (raise 61 t3)) (mul (raise 142 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 17 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 51 f.v1) (mul (raise 78 f.v7) (raise 98 f.v10))) (mul (mul (raise 98 f.v12) (raise 34 t3)) (mul (raise 64 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 46 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 152 f.v1) (raise 223 f.v7)) (mul (raise 280 f.v10) (raise 287 f.v12))) (mul (mul (raise 14 t2) (raise 78 t3)) (mul (raise 195 t4) (raise 7 t5)))) (by decide) rfl
        · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 87 f.v1) (raise 138 f.v7)) (mul (raise 182 f.v10) (raise 175 f.v12))) (mul (mul (raise 7 t2) (raise 51 t3)) (mul (raise 117 t4) (raise 7 t5)))) (by decide) rfl
    · rcases f.c23 with t4|t4
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,11⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 5 f.v12) (raise 2 f.v19))) (mul (raise 5 t2) (mul t3 t4))) (by decide) rfl
      · rcases f.c26 with t5|t5|t5|t5
        · exact PairBudget.finish 120 ⟨3,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 434 f.v1) (mul (raise 357 f.v7) (raise 692 f.v12))) (mul (mul (raise 240 t2) (raise 203 t3)) (mul (raise 452 t4) (raise 40 t5)))) (by decide) rfl
        · rcases f.c15 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 171 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 545 f.v1) (raise 260 f.v7)) (mul (raise 986 f.v12) (raise 636 f.v19))) (mul (mul (raise 986 t2) (raise 326 t3)) (mul (raise 261 t5) (raise 8 t6)))) (by decide) rfl
          · exact PairBudget.finish 55 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 173 f.v1) (raise 84 f.v7)) (mul (raise 314 f.v12) (raise 200 f.v19))) (mul (mul (raise 310 t2) (raise 106 t3)) (mul (raise 85 t5) (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 29 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 91 f.v1) (raise 44 f.v7)) (mul (raise 166 f.v12) (raise 106 f.v19))) (mul (mul (raise 166 t2) (raise 56 t3)) (mul (raise 43 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 137 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 427 f.v1) (raise 204 f.v7)) (mul (raise 782 f.v12) (raise 508 f.v19))) (mul (mul (raise 782 t2) (raise 258 t3)) (mul (raise 215 t5) (raise 8 t6)))) (by decide) rfl
          · exact PairBudget.finish 19 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 57 f.v1) (raise 28 f.v7)) (mul (raise 106 f.v12) (raise 68 f.v19))) (mul (mul (raise 104 t2) (raise 36 t3)) (mul (raise 31 t5) (raise 2 t6)))) (by decide) rfl
          · exact PairBudget.finish 41 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                (mul (mul (mul (raise 123 f.v1) (raise 60 f.v7)) (mul (raise 230 f.v12) (raise 148 f.v19))) (mul (mul (raise 230 t2) (raise 78 t3)) (mul (raise 63 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 25 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 93 f.v1) (raise 25 f.v2)) (mul (raise 84 f.v7) (raise 155 f.v12))) (mul (mul (raise 50 t2) (raise 32 t3)) (mul (raise 105 t4) (raise 9 t5)))) (by decide) rfl
        · exact PairBudget.finish 31 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (mul (raise 93 f.v1) (raise 31 f.v2)) (mul (raise 93 f.v7) (raise 176 f.v12))) (mul (mul (raise 62 t2) (raise 44 t3)) (mul (raise 114 t4) (raise 18 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step12 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t1 : cmp u ⟨0,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,1,3,0,10⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c31 with t2|t2
  · rcases f.c11 with t3|t3|t3|t3
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,7,0,46⟩ f.hu
          (mul (mul (raise 19 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 2 t1) (mul (raise 2 t2) (raise 6 t3)))) (by decide) rfl
    · exact step5 f t2 t3
    · exact step6 f t1 t2 t3
    · exact step7 f t2 t3
  · rcases f.c8 with t3|t3
    · rcases f.c11 with t4|t4|t4|t4
      · exact PairBudget.finish 125 ⟨0,0,0,172,0,121,0,0⟩ f.hu
            (mul (mul (raise 793 f.v1) (mul (raise 478 f.v12) (raise 13 t0))) (mul (raise 168 t1) (mul (raise 56 t3) (raise 422 t4)))) (by decide) rfl
      · exact step8 f t3 t4
      · exact step9 f t3 t4
      · exact step10 f t1 t3 t4
    · rcases f.c25 with t4|t4|t4
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,137⟩ f.hu
            (mul (mul (raise 27 f.v1) (mul (raise 8 f.v12) f.v14)) (mul (mul (raise 3 t1) t2) (mul (raise 15 t3) (raise 6 t4)))) (by decide) rfl
      · rcases f.c7 with t5|t5
        · rcases f.c14 with t6|t6|t6|t6|t6|t6
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,19⟩ f.hu
                (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t2)) (mul (raise 2 t3) (mul t4 t6))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,79⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 9 f.v12) (raise 4 t2))) (mul (mul (raise 11 t3) (raise 4 t4)) (mul t5 t6))) (by decide) rfl
          · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,128⟩ f.hu
                (mul (mul (raise 27 f.v1) (mul (raise 18 f.v12) (raise 9 t2))) (mul (mul (raise 22 t3) (raise 3 t4)) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
          · rcases f.c6 with t7|t7
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,68⟩ f.hu
                  (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 5 t3))) (mul (raise 5 t4) (mul t6 (raise 5 t7)))) (by decide) rfl
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,26⟩ f.hu
                  (mul (mul (raise 3 f.v1) (raise 2 f.v12)) (mul (raise 2 t6) (raise 5 t7))) (by decide) rfl
          · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,260⟩ f.hu
                (mul (mul (raise 53 f.v1) (mul (raise 26 f.v12) (raise 11 t2))) (mul (mul (raise 30 t3) (raise 17 t4)) (mul t5 (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,18⟩ f.hu
                (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul (raise 2 t3) (mul t4 t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,1,0,130⟩ f.hu
              (mul (mul (raise 27 f.v1) (mul (raise 12 f.v12) (raise 5 t2))) (mul (raise 15 t3) (mul (raise 7 t4) (raise 2 t5)))) (by decide) rfl
      · rcases f.c7 with t5|t5
        · rcases f.c24 with t6|t6|t6
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,45⟩ f.hu
                (mul (mul (raise 13 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 8 t3) (mul (raise 4 t4) (raise 3 t6)))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,58⟩ f.hu
                (mul (mul (raise 15 f.v1) (mul (raise 10 f.v12) (raise 2 t1))) (mul (mul (raise 13 t3) (raise 3 t4)) (mul t5 (raise 4 t6)))) (by decide) rfl
          · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,12⟩ f.hu
                (mul (mul (raise 3 f.v1) (mul (raise 3 f.v12) (raise 4 t3))) (mul t4 (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,72⟩ f.hu
              (mul (mul (raise 13 f.v1) (mul (raise 4 f.v12) (raise 2 t1))) (mul (raise 8 t3) (mul t4 (raise 2 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c5 with t1|t1
    · exact step3 f t0 t1
    · exact step4 f t0 t1
  · rcases f.c5 with t1|t1
    · exact step11 f t0 t1
    · exact step12 f t0 t1

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (_hj0 : 1*β ≤ α) (_hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u6 : (q^β) ≤ T*2 ∨
      (q^β) ≤ a*L*2 := by
    have hu := bc_00_0 d.d hr hc d.ht d.h1
    have he : min (i) (β) = β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u7 : a*(q^β)^3 ≤ b^3*L*2^3 ∨
      a*(q^β)^3 ≤ a*b*T*2^3 := by
    have hu := bc_00_1 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : (q^α) ≤ T*2^3 ∨
      (q^α) ≤ b*L*2^3 := by
    have hu := bc_00_2 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u11 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ b^4*L*2^8 ∨
      a*(q^α)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)^2 ≤ b^4*L*2^8 := by
    have hu := bc_00_5 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u14 : a*(q^β)*(q^i) ≤ b^3*T*2^5 ∨
      a*(q^β)*(q^i) ≤ a^4*T*2^5 ∨
      a*(q^β)*(q^i) ≤ a^4*b*L*2^5 ∨
      a*(q^α)^2*(q^β) ≤ b^3*T*2^5 ∨
      a*(q^α)^2*(q^β) ≤ a^4*T*2^5 ∨
      a*(q^α)^2*(q^β) ≤ a^4*b*L*2^5 := by
    have hu := bc_00_8 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u15 : a*(q^i) ≤ b^3*L*2^6 ∨
      a*(q^i) ≤ a*b*T*2^6 ∨
      a*(q^i) ≤ a^4*L*2^6 ∨
      a*(q^α)^2 ≤ b^3*L*2^6 ∨
      a*(q^α)^2 ≤ a*b*T*2^6 ∨
      a*(q^α)^2 ≤ a^4*L*2^6 := by
    have hu := bc_00_9 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (min (α+β*2) (α*2))) = min (i) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u23 : a*(q^i) ≤ a*b^3*L*2^6 ∨
      a*(q^i) ≤ a^2*b*T*2^6 := by
    have hu := bc_00_17 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*4) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u24 : a*(q^β)*(q^i) ≤ b^4*L*2^6 ∨
      a*(q^β)*(q^i) ≤ a^2*b^2*T*2^6 ∨
      a*(q^β)*(q^i) ≤ a^4*b*T*2^6 := by
    have hu := bc_00_18 d.d hr hc d.hbA d.ht d.h1
    have he : min (β+i) (β*5) = β+i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u25 : a*(q^β)^3 ≤ a*b*L*T*2^7 ∨
      a*(q^β)^3 ≤ a*b^2*L^2*2^7 ∨
      a*(q^β)^3 ≤ a^2*T^2*2^7 := by
    have hu := bc_00_19 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u26 : a*(q^β)^3 ≤ b^3*L*2^5 ∨
      a*(q^β)^3 ≤ a^4*L*2^5 ∨
      a*(q^α)^2 ≤ b^3*L*2^5 ∨
      a*(q^α)^2 ≤ a^4*L*2^5 := by
    have hu := bc_00_20 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u31 : a*(q^β)^3 ≤ b^2*L*T*2^5 ∨
      a*(q^β)^3 ≤ a*b*T^2*2^5 := by
    have hu := bc_00_25 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*3) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.hl (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_right hc] using d.common) d.size bk.v13 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) d.small bk.c20 u6 u7 u8 u11 u14 u15 u23 u24 u25 u26 u31)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0031

namespace stage0032
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  v20 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c8 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,3⟩
  c11 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩
  c17 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨3,0,0,0,0,2,0,8⟩
  c27 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c8 with t2|t2
    · rcases f.c11 with t3|t3
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,20,0,69⟩ f.hu
            (mul (mul (raise 31 f.v1) (mul (raise 10 f.v12) (raise 9 f.v20))) (mul (raise 6 t0) (mul (raise 2 t2) (raise 8 t3)))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,15,0,59⟩ f.hu
            (mul (mul (raise 32 f.v1) (mul (raise 18 f.v12) f.v19)) (mul (raise 3 t0) (mul (raise 18 t2) (raise 10 t3)))) (by decide) rfl
    · rcases f.c17 with t3|t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,49⟩ f.hu
            (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 f.v19))) (mul (raise 4 f.c27) (mul (raise 14 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 32 ⟨0,0,0,0,0,0,0,508⟩ f.hu
            (mul (mul (raise 172 f.v1) (mul (raise 98 f.v12) (raise 37 f.v19))) (mul (mul (raise 3 t0) (raise 47 f.c27)) (mul (raise 160 t2) (raise 2 t3)))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,0,0,64⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 10 f.v12) (raise 3 f.v19))) (mul (mul t0 (raise 5 f.c27)) (mul (raise 16 t2) (raise 2 t3)))) (by decide) rfl
  · rcases f.c11 with t1|t1
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,22⟩ f.hu
          (mul (mul (raise 7 f.v1) (raise 2 f.v12)) (mul (raise 2 f.v20) (mul t0 (raise 2 t1)))) (by decide) rfl
    · rcases f.c8 with t2|t2
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,21,0,94⟩ f.hu
            (mul (mul (raise 43 f.v1) (mul (raise 24 f.v12) (raise 2 f.v19))) (mul (raise 3 t0) (mul (raise 14 t1) (raise 24 t2)))) (by decide) rfl
      · rcases f.c17 with t3|t3|t3
        · exact PairBudget.finish 11 ⟨0,0,0,0,0,11,0,256⟩ f.hu
              (mul (mul (raise 59 f.v1) (mul (raise 2 f.v8) (raise 16 f.v12))) (mul t0 (mul (raise 28 t2) (raise 16 t3)))) (by decide) rfl
        · exact PairBudget.finish 68 ⟨0,0,0,0,0,0,0,1403⟩ f.hu
              (mul (mul (raise 375 f.v1) (mul (raise 65 f.v8) (raise 18 f.v12))) (mul (mul (raise 104 f.v19) (raise 46 t0)) (mul (raise 340 t2) (raise 9 t3)))) (by decide) rfl
        · exact PairBudget.finish 14 ⟨0,0,0,0,0,0,0,329⟩ f.hu
              (mul (mul (raise 47 f.v1) (mul (raise 14 f.v3) f.v8)) (mul (raise 6 t0) (mul (raise 20 t2) (raise 25 t3)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (hj0 : 2*β ≤ α) (_hj1 : α ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u8 : (q^β)^2 ≤ T*2^3 ∨
      (q^β)^2 ≤ b*L*2^3 := by
    have hu := bc_00_2 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u11 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ b^4*L*2^8 := by
    have hu := bc_00_5 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = i := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u17 : a*(q^α)*(q^β) ≤ b^2*L*T*2^8 ∨
      a*(q^α)*(q^β) ≤ a*T^2*2^8 ∨
      a*(q^α)*(q^β) ≤ a^3*L^2*2^8 := by
    have hu := bc_00_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u27 : a*(q^α)*(q^β) ≤ b^2*T^2*2^7 := by
    have hu := bc_00_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.h3 d.v12 d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small u8 u11 u17 u27)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0032

namespace stage0033
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  v20 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c27 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,0⟩ f.hu
      (mul (mul (raise 32 f.v0) (mul (raise 32 f.v1) (raise 7 f.v7))) (mul (mul (raise 28 f.v12) (raise 24 f.v19)) (mul (raise 32 f.v20) (raise 14 f.c27)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (hj0 : 3*β ≤ α) (_hj1 : α ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u27 : a*(q^α)*(q^β) ≤ b^2*T^2*2^7 := by
    have hu := bc_00_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.hl d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) u27)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0033

namespace stage0034
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  v20 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,111⟩ f.hu
      (mul (mul (raise 4 f.v0) (raise 11 f.v1)) (mul (raise 10 f.v3) (mul (raise 6 f.v19) (raise 7 f.v20)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B3 b (q^β) (q^i) L)
    (_hc : β ≤ α) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (hj0 : 4*β ≤ α) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0))
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0034

namespace stage0041
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v9 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,2,0,0,0,0⟩
  c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,3⟩
  c10 : cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩
  c18 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,6⟩
  c21 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,5⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,5⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c3 with t0|t0
  · rcases f.c10 with t1|t1|t1
    · rcases f.c18 with t2|t2
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,14,0,123⟩ f.hu
            (mul (mul (raise 19 f.v1) (mul (raise 5 f.v12) (raise 3 f.v14))) (mul (raise 5 t0) (mul (raise 2 t1) (raise 4 t2)))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,16,0,137⟩ f.hu
            (mul (mul (raise 19 f.v1) (mul (raise 3 f.v12) (raise 5 f.v14))) (mul t0 (mul (raise 4 t1) (raise 2 t2)))) (by decide) rfl
    · rcases f.c18 with t2|t2
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,121⟩ f.hu
            (mul (mul (raise 18 f.v1) (mul (raise 4 f.v10) (raise 5 f.v12))) (mul (raise 3 f.v14) (mul (raise 5 t1) (raise 3 t2)))) (by decide) rfl
      · rcases f.c21 with t3|t3|t3|t3
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,100⟩ f.hu
              (mul (mul (raise 18 f.v1) (mul (raise 7 f.v10) (raise 8 f.v12))) (mul (raise 5 t1) (mul (raise 3 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,20⟩ f.hu
              (mul (mul (raise 3 f.v1) (raise 4 f.v10)) (mul (raise 2 f.v12) (mul (raise 2 t1) t3))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,22,0,125⟩ f.hu
              (mul (mul (raise 21 f.v1) (mul (raise 11 f.v10) (raise 10 f.v12))) (mul (raise 4 t1) (mul (raise 6 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,85⟩ f.hu
              (mul (mul (raise 12 f.v1) (mul (raise 16 f.v10) (raise 8 f.v12))) (mul (raise 5 t1) (mul (raise 3 t2) (raise 3 t3)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,8⟩ f.hu
          (mul (mul f.v9 (raise 6 f.v10)) (mul (raise 2 f.v12) (mul (raise 2 t0) (raise 3 t1)))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,77⟩ f.hu
        (mul (mul (raise 9 f.v1) (raise 4 f.v14)) (mul f.v19 (raise 4 t0))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 4*β ≤ i) (_hj0 : 1*β ≤ α) (hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u3 : (q^α) ≤ T*2^3 ∨
      (q^α) ≤ b*L*2^3 := by
    have hu := bc_00_2 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : a*(q^α)^2 ≤ b^3*L*2^6 ∨
      a*(q^α)^2 ≤ a*b*T*2^6 ∨
      a*(q^α)^2 ≤ a^4*L*2^6 := by
    have hu := bc_00_9 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (min (α+β*2) (α*2))) = α*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u18 : a*(q^β)^4 ≤ a*b^3*L*2^6 ∨
      a*(q^β)^4 ≤ a^2*b*T*2^6 := by
    have hu := bc_00_17 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*4) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u21 : a*(q^β)^3 ≤ b^3*L*2^5 ∨
      a*(q^β)^3 ≤ a^4*L*2^5 ∨
      a*(q^α)^2 ≤ b^3*L*2^5 ∨
      a*(q^α)^2 ≤ a^4*L*2^5 := by
    have hu := bc_00_20 d.d hr hc d.hbA d.ht d.h1
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA (Nat.pow_le_pow_right d.d.pq.pos hc) (by simpa only [min_eq_right hc] using d.common) d.size bk.v13 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj1) u3 u10 u18 u21)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0041

namespace stage0042
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c3 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,3⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,3⟩
  c4 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,4⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,4⟩
  c6 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩
  c8 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,7⟩
  c10 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩
  c12 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨3,0,0,0,0,2,0,8⟩
  c22 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t1 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c12 with t3|t3|t3
  · rcases f.c6 with t4|t4|t4|t4
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,59⟩ f.hu
          (mul (mul (raise 20 f.v1) (mul (raise 7 f.v12) (raise 4 t1))) (mul (raise 5 t2) (mul (raise 4 t3) (raise 3 t4)))) (by decide) rfl
    · rcases f.c4 with t5|t5
      · rcases f.c3 with t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,67⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul (raise 4 t5) (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,55⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 6 t3) (mul t5 (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,11⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 3 f.v12) t2)) (mul t3 (mul t4 (raise 2 t5)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,23⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t1 (mul t2 t4))) (by decide) rfl
    · rcases f.c4 with t5|t5
      · rcases f.c3 with t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,67⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul (raise 4 t5) (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,55⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 6 t3) (mul t5 (raise 3 t6)))) (by decide) rfl
      · rcases f.c8 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,78⟩ f.hu
              (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 t2))) (mul (raise 4 t4) (mul (raise 8 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,18,0,101⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 16 f.v12) (raise 5 t2))) (mul (raise 3 t4) (mul (raise 16 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,5⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 8 f.v12) t2)) (mul (raise 3 t4) (mul (raise 4 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 18 ⟨0,0,0,0,0,58,0,371⟩ f.hu
              (mul (mul (raise 69 f.v1) (mul (raise 36 f.v12) (raise 15 t2))) (mul (raise 17 t4) (mul (raise 32 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul t4 (mul (raise 4 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,16⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul t4 (mul t5 t6))) (by decide) rfl
  · rcases f.c4 with t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,20⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul t2 (mul t3 (raise 2 t4)))) (by decide) rfl
    · rcases f.c6 with t5|t5|t5|t5
      · exact PairBudget.finish 12 ⟨0,0,0,0,0,45,0,217⟩ f.hu
            (mul (mul (raise 60 f.v1) (mul (raise 17 f.v12) (raise 16 t1))) (mul (raise 15 t2) (mul (raise 8 t4) (raise 9 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,43⟩ f.hu
            (mul (mul (raise 12 f.v1) (mul (raise 8 f.v12) t1)) (mul (raise 3 t2) (mul (raise 8 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,23⟩ f.hu
            (mul (mul (raise 5 f.v1) f.v12) (mul t1 (mul t2 t5))) (by decide) rfl
      · rcases f.c8 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,78⟩ f.hu
              (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 t2))) (mul (raise 8 t4) (mul (raise 4 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,18,0,101⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 16 f.v12) (raise 5 t2))) (mul (raise 16 t4) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,5⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 8 f.v12) t2)) (mul (raise 4 t4) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 18 ⟨0,0,0,0,0,58,0,371⟩ f.hu
              (mul (mul (raise 69 f.v1) (mul (raise 36 f.v12) (raise 15 t2))) (mul (raise 32 t4) (mul (raise 17 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul (raise 4 t4) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,16⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul t4 (mul t5 t6))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,1,0,0,0,33⟩ f.hu
        (mul (mul (raise 7 f.v1) (raise 2 f.v14)) (mul (raise 2 t1) (raise 5 t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t1 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨4,0,0,0,0,1,0,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c12 with t3|t3|t3
  · rcases f.c6 with t4|t4|t4|t4
    · exact PairBudget.finish 11 ⟨0,0,0,17,0,15,0,0⟩ f.hu
          (mul (mul (raise 22 f.v0) (mul (raise 55 f.v1) (raise 43 f.v12))) (mul (raise 18 t2) (mul (raise 22 t3) (raise 21 t4)))) (by decide) rfl
    · rcases f.c4 with t5|t5
      · rcases f.c3 with t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,67⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul (raise 4 t5) (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,55⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 6 t3) (mul t5 (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,11⟩ f.hu
            (mul (mul (raise 4 f.v1) (mul (raise 3 f.v12) t2)) (mul t3 (mul t4 (raise 2 t5)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,21⟩ f.hu
          (mul (mul (raise 2 f.v0) (mul (raise 5 f.v1) (raise 2 f.v12))) (mul t2 (mul t3 t4))) (by decide) rfl
    · rcases f.c4 with t5|t5
      · rcases f.c3 with t6|t6
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,6,0,67⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 3 t3) (mul (raise 4 t5) (raise 3 t6)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,55⟩ f.hu
              (mul (mul (raise 14 f.v1) (mul (raise 6 f.v12) (raise 2 t2))) (mul (raise 6 t3) (mul t5 (raise 3 t6)))) (by decide) rfl
      · rcases f.c8 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,78⟩ f.hu
              (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 t2))) (mul (raise 4 t4) (mul (raise 8 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,18,0,101⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 16 f.v12) (raise 5 t2))) (mul (raise 3 t4) (mul (raise 16 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,5⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 8 f.v12) t2)) (mul (raise 3 t4) (mul (raise 4 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 18 ⟨0,0,0,0,0,58,0,371⟩ f.hu
              (mul (mul (raise 69 f.v1) (mul (raise 36 f.v12) (raise 15 t2))) (mul (raise 17 t4) (mul (raise 32 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul t4 (mul (raise 4 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,16⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul t4 (mul t5 t6))) (by decide) rfl
  · rcases f.c4 with t4|t4
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,20⟩ f.hu
          (mul (mul (raise 4 f.v1) (raise 2 f.v12)) (mul t2 (mul t3 (raise 2 t4)))) (by decide) rfl
    · rcases f.c6 with t5|t5|t5|t5
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,15,0,83⟩ f.hu
            (mul (mul (raise 16 f.v0) (mul (raise 20 f.v1) (raise 11 f.v12))) (mul (raise 5 t2) (mul (raise 8 t4) (raise 3 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,15⟩ f.hu
            (mul (mul f.v0 (mul (raise 4 f.v1) (raise 3 f.v12))) (mul t2 (mul (raise 3 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,25⟩ f.hu
            (mul (mul (raise 3 f.v0) (mul (raise 5 f.v1) (raise 2 f.v12))) (mul t2 (mul t4 t5))) (by decide) rfl
      · rcases f.c8 with t6|t6|t6|t6|t6|t6
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,78⟩ f.hu
              (mul (mul (raise 16 f.v1) (mul (raise 9 f.v12) (raise 3 t2))) (mul (raise 8 t4) (mul (raise 4 t5) t6))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,18,0,101⟩ f.hu
              (mul (mul (raise 23 f.v1) (mul (raise 16 f.v12) (raise 5 t2))) (mul (raise 16 t4) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,5⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 8 f.v12) t2)) (mul (raise 4 t4) (mul (raise 3 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 18 ⟨0,0,0,0,0,58,0,371⟩ f.hu
              (mul (mul (raise 69 f.v1) (mul (raise 36 f.v12) (raise 15 t2))) (mul (raise 32 t4) (mul (raise 17 t5) (raise 4 t6)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
              (mul (mul (raise 7 f.v1) (mul (raise 4 f.v12) (raise 2 t2))) (mul (raise 4 t4) (mul t5 t6))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,16⟩ f.hu
              (mul (mul (raise 3 f.v1) (mul (raise 2 f.v12) t2)) (mul t4 (mul t5 t6))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨5,0,0,0,0,0,0,104⟩ f.hu
        (mul (mul (raise 19 f.v1) (raise 7 t1)) (mul (raise 3 t2) (raise 16 t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t1|t1
  · rcases f.c10 with t2|t2|t2
    · rcases f.c3 with t3|t3
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,145⟩ f.hu
            (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 2 f.v19))) (mul (raise 3 t1) (mul (raise 6 t2) (raise 7 t3)))) (by decide) rfl
      · rcases f.c12 with t4|t4|t4
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,4,0,73⟩ f.hu
              (mul (mul (raise 16 f.v1) (raise 5 f.v12)) (mul f.v14 (mul (raise 6 t3) (raise 5 t4)))) (by decide) rfl
        · exact PairBudget.finish 16 ⟨0,0,0,3,0,56,0,417⟩ f.hu
              (mul (mul (raise 93 f.v1) (raise 26 f.v12)) (mul (raise 6 t1) (mul (raise 24 t2) (raise 13 t4)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,1,0,0,0,33⟩ f.hu
              (mul (mul (raise 7 f.v1) (raise 2 f.v14)) (mul (raise 2 t1) (raise 5 t4))) (by decide) rfl
    · rcases f.c6 with t3|t3|t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,89⟩ f.hu
            (mul (mul (raise 9 f.v0) (mul (raise 20 f.v1) (raise 6 f.v12))) (mul t1 (mul (raise 5 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,27,0,147⟩ f.hu
            (mul (mul (raise 36 f.v1) (mul (raise 10 f.v12) f.v19)) (mul (raise 5 t1) (mul (raise 10 t2) (raise 3 t3)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,63⟩ f.hu
            (mul (mul (raise 7 f.v0) (raise 13 f.v1)) (mul (raise 4 f.v12) (mul (raise 3 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,23⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul f.v19 (mul (raise 2 t2) t3))) (by decide) rfl
    · exact step0 f t1 t2
  · rcases f.c10 with t2|t2|t2
    · rcases f.c3 with t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,90⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) (raise 2 f.v19))) (mul t1 (mul (raise 4 t2) (raise 4 t3)))) (by decide) rfl
      · rcases f.c12 with t4|t4|t4
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,67⟩ f.hu
              (mul (mul (raise 16 f.v1) (raise 6 f.v12)) (mul f.c22 (mul (raise 8 t3) (raise 4 t4)))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,150⟩ f.hu
              (mul (mul (raise 27 f.v1) (raise 4 f.v12)) (mul (raise 3 t1) (mul (raise 12 t3) (raise 2 t4)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,2,0,45⟩ f.hu
              (mul (mul (raise 9 f.v1) (mul (raise 2 f.v12) f.c22)) (mul t1 (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
    · rcases f.c6 with t3|t3|t3|t3
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,89⟩ f.hu
            (mul (mul (raise 12 f.v0) (mul (raise 20 f.v1) (raise 7 f.v12))) (mul f.v19 (mul (raise 6 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,49⟩ f.hu
            (mul (mul (raise 5 f.v0) (mul (raise 12 f.v1) (raise 5 f.v12))) (mul (raise 2 f.v19) (mul (raise 5 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,10,0,63⟩ f.hu
            (mul (mul (raise 7 f.v0) (raise 13 f.v1)) (mul (raise 4 f.v12) (mul (raise 3 t2) t3))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,23⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul f.v19 (mul (raise 2 t2) t3))) (by decide) rfl
    · exact step1 f t1 t2

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ b-a) (_hk0 : 4*β ≤ i) (_hj0 : 2*β ≤ α) (hj1 : α ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u3 : (q^β)^2 ≤ T*2^3 ∨
      (q^β)^2 ≤ b*L*2^3 := by
    have hu := bc_00_2 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u4 : a*(q^α)*(q^β) ≤ b^3*L*2^4 ∨
      a*(q^α)*(q^β) ≤ a*b*T*2^4 := by
    have hu := bc_00_3 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u6 : a*(q^i) ≤ b^2*T*2^8 ∨
      a*(q^i) ≤ b^4*L*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ b^4*L*2^8 := by
    have hu := bc_00_5 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^i) ≤ b^2*T*2^7 ∨
      a*(q^i) ≤ b^4*L*2^7 ∨
      a*(q^i) ≤ a^2*b*T*2^7 ∨
      a*(q^α)^2 ≤ b^2*T*2^7 ∨
      a*(q^α)^2 ≤ b^4*L*2^7 ∨
      a*(q^α)^2 ≤ a^2*b*T*2^7 := by
    have hu := bc_00_7 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*6) (min (α+β*3) (α*2))) = min (i) (α*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : a*(q^β)^4 ≤ b^3*L*2^6 ∨
      a*(q^β)^4 ≤ a*b*T*2^6 ∨
      a*(q^β)^4 ≤ a^4*L*2^6 := by
    have hu := bc_00_9 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (min (α+β*2) (α*2))) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u12 : a*(q^α)*(q^β) ≤ b^2*L*T*2^8 ∨
      a*(q^α)*(q^β) ≤ a*T^2*2^8 ∨
      a*(q^α)*(q^β) ≤ a^3*L^2*2^8 := by
    have hu := bc_00_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u22 : a*(q^α)*(q^β) ≤ b^2*T^2*2^7 := by
    have hu := bc_00_21 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.size bk.v13 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj1) d.small u3 u4 u6 u8 u10 u12 u22)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0042

end AtBC

end RedBOneOutsideHighValuationAux
