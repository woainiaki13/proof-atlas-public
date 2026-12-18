import Conjectures.OddPerfect.RedBOneOutsideHighValuation.BCCases1

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

namespace stage0133
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v7 : cmp u ⟨0,0,0,0,0,0,0,2⟩ ⟨0,0,0,0,0,1,0,0⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v19 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  v20 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c34 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,8⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
      (mul (mul (mul (raise 16 f.v0) (raise 16 f.v1)) (mul (raise 2 f.v3) (raise 5 f.v7))) (mul (mul (raise 14 f.v12) (raise 14 f.v19)) (mul (raise 18 f.v20) (raise 7 f.c34)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B3 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 3*β ≤ i) (hk1 : i ≤ 4*β) (hj0 : 3*β ≤ α) (_hj1 : α ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u34 : a*(q^α)*(q^β) ≤ b^2*T^2*2^8 := by
    have hu := bc_01_28 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 d.hl d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hk1) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) u34)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0133

namespace stage0141
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v14 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  v19 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,2,0,0,0,0⟩
  c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c3 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,7⟩
  c12 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,8⟩
  c13 : cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,8⟩
  c26 : cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨2,2,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,1,8⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c3 with t0|t0
  · rcases f.c2 with t1|t1
    · rcases f.c13 with t2|t2
      · rcases f.c12 with t3|t3|t3
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,173⟩ f.hu
              (mul (mul (raise 33 f.v1) (mul (raise 8 f.v12) (raise 4 f.v14))) (mul (raise 4 t0) (mul (raise 5 t2) (raise 3 t3)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,56⟩ f.hu
              (mul (mul (raise 11 f.v1) (raise 3 f.v12)) (mul f.v14 (mul (raise 3 t2) t3))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,20⟩ f.hu
              (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul t0 (mul t2 t3))) (by decide) rfl
      · rcases f.c26 with t3|t3|t3
        · rcases f.c12 with t4|t4|t4
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,26,0,167⟩ f.hu
                (mul (mul (raise 31 f.v1) (mul (raise 8 f.v12) (raise 4 f.v14))) (mul (raise 4 t2) (mul (raise 7 t3) t4))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,56⟩ f.hu
                (mul (mul (raise 11 f.v1) (raise 3 f.v12)) (mul f.v14 (mul (raise 3 t3) t4))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,17,0,102⟩ f.hu
                (mul (mul (raise 20 f.v1) (mul (raise 6 f.v12) (raise 2 f.v14))) (mul (raise 3 t2) (mul (raise 5 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,12,0,86⟩ f.hu
              (mul (mul (raise 15 f.v1) (mul (raise 5 f.v12) (raise 3 f.v14))) (mul (raise 5 t1) (mul (raise 2 t2) (raise 6 t3)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,22⟩ f.hu
              (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul t1 (mul (raise 4 t2) (raise 3 t3)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,73⟩ f.hu
          (mul (mul (raise 9 f.v1) (raise 4 f.v14)) (mul f.v19 (raise 4 t1))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,24⟩ f.hu
        (mul (mul (raise 5 f.v1) f.v2) (mul (raise 4 f.v10) (mul (raise 2 f.v12) (raise 2 t0)))) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 4*β ≤ i) (_hj0 : 1*β ≤ α) (hj1 : α ≤ 2*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u2 : (q^α) ≤ T*2^4 ∨
      (q^α) ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u3 : a*(q^α)*(q^β) ≤ b^3*L*2^7 ∨
      a*(q^α)*(q^β) ≤ a*T*2^7 := by
    have hu := bc_01_2 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u12 : a*(q^β)^4 ≤ b^2*T*2^8 ∨
      a*(q^β)^4 ≤ b^4*L*2^8 ∨
      a*(q^β)^4 ≤ a^2*b*T*2^8 := by
    have hu := bc_01_11 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (β*4) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u13 : a*(q^α)*(q^β)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a*b^3*L*2^8 := by
    have hu := bc_01_12 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β*2)) = α+β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u26 : a*(q^α)*(q^β)^2 ≤ b^2*T*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a^2*b^2*L*2^8 ∨
      a*(q^α)*(q^β)^2 ≤ a^3*T*2^8 := by
    have hu := bc_01_25 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β*2)) = α+β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.bigA d.bigB (by simpa only [min_eq_right hc] using d.common) d.size bk.v13 (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj1) u2 u3 u12 u13 u26)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0141

namespace stage0142
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v10 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v19 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,3,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c2 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c3 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,7⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,1,7⟩
  c9 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩
  c10 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,8⟩
  c11 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨3,0,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨3,0,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩ ∨
    cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,1,9⟩
  c14 : cmp u ⟨1,0,1,0,0,0,0,0⟩ ⟨0,2,0,0,0,2,0,9⟩ ∨
    cmp u ⟨1,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩ ∨
    cmp u ⟨1,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,1,1,9⟩
  c17 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,11⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,2,11⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,11⟩ ∨
    cmp u ⟨1,0,1,2,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,11⟩
  c31 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,9⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c2 with t1|t1
  · rcases f.c3 with t2|t2
    · rcases f.c10 with t3|t3
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
            (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul (raise 4 t1) (mul t2 (raise 3 t3)))) (by decide) rfl
      · rcases f.c9 with t4|t4|t4|t4
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,28⟩ f.hu
              (mul (mul (raise 11 f.v1) (mul (raise 5 f.v12) t1)) (mul (raise 3 t2) (mul (raise 3 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,6⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t1)) (mul t2 (mul (raise 2 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,15,0,80⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 8 f.v12) (raise 2 t1))) (mul (raise 5 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
        · rcases f.c11 with t5|t5|t5|t5|t5|t5|t5|t5|t5
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,16,0,70⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 11 f.v12) (raise 7 t1))) (mul (raise 3 t3) (mul (raise 9 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,20⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 5 f.v12) (raise 3 t1))) (mul (raise 2 t3) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,14⟩ f.hu
                (mul (mul (raise 8 f.v1) (mul (raise 5 f.v12) (raise 2 t1))) (mul (raise 2 t3) (mul (raise 4 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,80⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 10 f.v12) (raise 5 t1))) (mul (raise 4 t3) (mul (raise 8 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,30⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 4 f.v12) t1)) (mul (raise 3 t3) (mul (raise 2 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,24⟩ f.hu
                (mul (mul (raise 8 f.v1) (raise 4 f.v12)) (mul (raise 3 t3) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,16,0,83⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 10 f.v12) (raise 8 t1))) (mul t3 (mul (raise 9 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,33⟩ f.hu
                (mul (mul (raise 9 f.v1) (raise 4 f.v12)) (mul (raise 4 t1) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,27⟩ f.hu
                (mul (mul (raise 8 f.v1) (raise 4 f.v12)) (mul (raise 3 t1) (mul (raise 4 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,30⟩ f.hu
          (mul (mul (raise 5 f.v0) (raise 7 f.v1)) (mul f.v10 (mul (raise 2 f.v12) (raise 2 t2)))) (by decide) rfl
  · rcases f.c31 with t2|t2
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,2,1,53⟩ f.hu
          (mul (mul (raise 16 f.v1) (raise 6 f.v12)) (mul (raise 8 t1) (raise 5 t2))) (by decide) rfl
    · rcases f.c14 with t3|t3|t3
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,13⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 3 t1) (mul t2 t3))) (by decide) rfl
      · exact PairBudget.finish 12 ⟨0,0,0,0,0,0,0,162⟩ f.hu
            (mul (mul (raise 57 f.v1) (mul (raise 22 f.v12) (raise 14 f.v19))) (mul (mul (raise 2 t0) (raise 60 t1)) (mul (raise 4 t2) (raise 7 t3)))) (by decide) rfl
      · rcases f.c17 with t4|t4|t4|t4|t4|t4
        · exact PairBudget.finish 13 ⟨0,0,0,0,0,0,0,150⟩ f.hu
              (mul (mul (raise 62 f.v1) (mul (raise 19 f.v12) (raise 3 f.v19))) (mul (mul (raise 8 t0) (raise 46 t1)) (mul (raise 18 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,64⟩ f.hu
              (mul (mul (raise 29 f.v1) (mul (raise 9 f.v12) (raise 4 t0))) (mul (raise 19 t1) (mul (raise 9 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,54⟩ f.hu
              (mul (mul (raise 24 f.v1) (mul (raise 8 f.v12) (raise 2 f.v19))) (mul (mul (raise 3 t0) (raise 19 t1)) (mul (raise 6 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 14 ⟨0,0,0,0,0,0,0,168⟩ f.hu
              (mul (mul (raise 66 f.v1) (mul (raise 20 f.v12) (raise 4 f.v19))) (mul (mul (raise 8 t0) (raise 50 t1)) (mul (raise 19 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,0,0,82⟩ f.hu
              (mul (mul (raise 33 f.v1) (mul (raise 10 f.v12) f.v19)) (mul (mul (raise 4 t0) (raise 23 t1)) (mul (raise 10 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 6 ⟨0,0,0,0,0,0,0,72⟩ f.hu
              (mul (mul (raise 28 f.v1) (mul (raise 9 f.v12) (raise 3 f.v19))) (mul (mul (raise 3 t0) (raise 23 t1)) (mul (raise 7 t3) t4))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c3 with t1|t1
  · rcases f.c2 with t2|t2
    · rcases f.c10 with t3|t3
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,40⟩ f.hu
            (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul t1 (mul (raise 4 t2) (raise 3 t3)))) (by decide) rfl
      · rcases f.c9 with t4|t4|t4|t4
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,28⟩ f.hu
              (mul (mul (raise 11 f.v1) (mul (raise 5 f.v12) (raise 3 t1))) (mul t2 (mul (raise 3 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,6⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) t1)) (mul t2 (mul (raise 2 t3) t4))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,15,0,80⟩ f.hu
              (mul (mul (raise 22 f.v1) (mul (raise 8 f.v12) (raise 5 t1))) (mul (raise 2 t2) (mul (raise 3 t3) (raise 3 t4)))) (by decide) rfl
        · rcases f.c11 with t5|t5|t5|t5|t5|t5|t5|t5|t5
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,16,0,70⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 11 f.v12) (raise 7 t2))) (mul (raise 3 t3) (mul (raise 9 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,20⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 5 f.v12) (raise 3 t2))) (mul (raise 2 t3) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,14⟩ f.hu
                (mul (mul (raise 8 f.v1) (mul (raise 5 f.v12) (raise 2 t2))) (mul (raise 2 t3) (mul (raise 4 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,80⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 10 f.v12) (raise 5 t2))) (mul (raise 4 t3) (mul (raise 8 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,30⟩ f.hu
                (mul (mul (raise 9 f.v1) (mul (raise 4 f.v12) t2)) (mul (raise 3 t3) (mul (raise 2 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,24⟩ f.hu
                (mul (mul (raise 8 f.v1) (raise 4 f.v12)) (mul (raise 3 t3) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,16,0,83⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 10 f.v12) (raise 8 t2))) (mul t3 (mul (raise 9 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,33⟩ f.hu
                (mul (mul (raise 9 f.v1) (raise 4 f.v12)) (mul (raise 4 t2) (mul (raise 3 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,27⟩ f.hu
                (mul (mul (raise 8 f.v1) (raise 4 f.v12)) (mul (raise 3 t2) (mul (raise 4 t4) t5))) (by decide) rfl
    · rcases f.c31 with t3|t3
      · exact PairBudget.finish 6 ⟨0,0,0,1,0,4,0,104⟩ f.hu
            (mul (mul (raise 32 f.v1) f.v8) (mul (raise 10 f.v12) (mul (raise 16 t2) (raise 10 t3)))) (by decide) rfl
      · rcases f.c14 with t4|t4|t4
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,13⟩ f.hu
              (mul (mul (raise 5 f.v1) (raise 2 f.v12)) (mul (raise 3 t2) (mul t3 t4))) (by decide) rfl
        · exact PairBudget.finish 9 ⟨0,0,0,0,0,0,0,127⟩ f.hu
              (mul (mul (raise 42 f.v1) (mul (raise 16 f.v12) (raise 11 f.v19))) (mul (mul t0 (raise 45 t2)) (mul (raise 3 t3) (raise 5 t4)))) (by decide) rfl
        · rcases f.c17 with t5|t5|t5|t5|t5|t5
          · exact PairBudget.finish 21 ⟨0,0,0,0,0,0,0,294⟩ f.hu
                (mul (mul (raise 94 f.v1) (mul (raise 27 f.v12) (raise 11 f.v19))) (mul (mul (raise 8 t0) (raise 78 t2)) (mul (raise 26 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 10 ⟨0,0,0,0,0,0,0,136⟩ f.hu
                (mul (mul (raise 45 f.v1) (mul (raise 13 f.v12) (raise 4 f.v19))) (mul (mul (raise 4 t0) (raise 35 t2)) (mul (raise 13 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,108⟩ f.hu
                (mul (mul (raise 36 f.v1) (mul (raise 11 f.v12) (raise 5 f.v19))) (mul (mul (raise 3 t0) (raise 31 t2)) (mul (raise 9 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 22 ⟨0,0,0,0,0,0,0,312⟩ f.hu
                (mul (mul (raise 98 f.v1) (mul (raise 28 f.v12) (raise 12 f.v19))) (mul (mul (raise 8 t0) (raise 82 t2)) (mul (raise 27 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 11 ⟨0,0,0,0,0,0,0,154⟩ f.hu
                (mul (mul (raise 49 f.v1) (mul (raise 14 f.v12) (raise 5 f.v19))) (mul (mul (raise 4 t0) (raise 39 t2)) (mul (raise 14 t4) t5))) (by decide) rfl
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,0,0,126⟩ f.hu
                (mul (mul (raise 40 f.v1) (mul (raise 12 f.v12) (raise 6 f.v19))) (mul (mul (raise 3 t0) (raise 35 t2)) (mul (raise 10 t4) t5))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,30⟩ f.hu
        (mul (mul (raise 4 f.v0) (raise 7 f.v1)) (mul f.v2 (mul (raise 2 f.v12) (raise 2 t1)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · exact step0 f t0
  · exact step1 f t0

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 4*β ≤ i) (_hj0 : 2*β ≤ α) (hj1 : α ≤ 3*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u2 : (q^β)^2 ≤ T*2^4 ∨
      (q^β)^2 ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u3 : a*(q^β)^3 ≤ b^3*L*2^7 ∨
      a*(q^β)^3 ≤ a*T*2^7 := by
    have hu := bc_01_2 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α+β)) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u9 : a*(q^i) ≤ b^2*T*2^9 ∨
      a*(q^i) ≤ a*b^3*L*2^9 ∨
      a*(q^α)*(q^β)^2 ≤ b^2*T*2^9 ∨
      a*(q^α)*(q^β)^2 ≤ a*b^3*L*2^9 := by
    have hu := bc_01_8 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : a*(q^α)*(q^β) ≤ b^3*L*2^8 ∨
      a*(q^α)*(q^β) ≤ a*b*T*2^8 := by
    have hu := bc_01_9 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u11 : a*(q^i) ≤ b^2*T*2^9 ∨
      a*(q^i) ≤ a*b^3*L*2^9 ∨
      a*(q^i) ≤ a^3*T*2^9 ∨
      a*(q^β)^5 ≤ b^2*T*2^9 ∨
      a*(q^β)^5 ≤ a*b^3*L*2^9 ∨
      a*(q^β)^5 ≤ a^3*T*2^9 ∨
      a*(q^α)^2 ≤ b^2*T*2^9 ∨
      a*(q^α)^2 ≤ a*b^3*L*2^9 ∨
      a*(q^α)^2 ≤ a^3*T*2^9 := by
    have hu := bc_01_10 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*3) (α*2))) = min (i) (min (β*5) (α*2)) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u14 : a*(q^α) ≤ b^2*L^2*2^9 ∨
      a*(q^α) ≤ a*T^2*2^9 ∨
      a*(q^α) ≤ a^2*L*T*2^9 := by
    have hu := bc_01_13 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α)) = α := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u17 : a*(q^i) ≤ b^2*L*T*2^11 ∨
      a*(q^i) ≤ b^3*L^2*2^11 ∨
      a*(q^i) ≤ a*b*T^2*2^11 ∨
      a*(q^α)*(q^β)^2 ≤ b^2*L*T*2^11 ∨
      a*(q^α)*(q^β)^2 ≤ b^3*L^2*2^11 ∨
      a*(q^α)*(q^β)^2 ≤ a*b*T^2*2^11 := by
    have hu := bc_01_16 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (α+β*2) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u31 : a*(q^α)*(q^β) ≤ b^2*L*T*2^9 ∨
      a*(q^α)*(q^β) ≤ a*b*T^2*2^9 := by
    have hu := bc_01_30 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.bigB d.v12 (by simpa only [min_eq_right hc] using d.common) d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj1) d.small u2 u3 u9 u10 u11 u14 u17 u31)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0142

namespace stage0143
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v18 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  v19 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,4,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c2 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩
  c4 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩
  c5 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩
  c6 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,10⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,10⟩
  c8 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,3,0,0,0,1,1,12⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,2,0,12⟩ ∨
    cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨1,0,0,0,0,0,2,12⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,12⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨0,4,0,0,0,2,0,12⟩ ∨
    cmp u ⟨1,0,1,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,12⟩
  c9 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,9⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,9⟩
  c10 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,8⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,8⟩
  c14 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,2,0,0,0,2,0,9⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩ ∨
    cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,0,1,1,9⟩
  c15 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,0,2,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,2,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨2,1,0,0,0,1,1,10⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨4,0,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,2,0,0,0,0,2,10⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨1,2,0,0,0,2,0,10⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨2,1,0,0,0,1,1,10⟩ ∨
    cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨4,0,0,0,0,2,0,10⟩
  c17 : cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,2,0,11⟩ ∨
    cmp u ⟨1,0,0,0,1,0,0,0⟩ ⟨1,1,0,0,0,0,2,11⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,11⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,3,0,0,0,2,0,11⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,11⟩
  c18 : cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,7⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,7⟩ ∨
    cmp u ⟨1,0,1,1,0,0,0,0⟩ ⟨2,1,0,0,0,2,0,7⟩
  c31 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩ ∨
    cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,9⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma step0 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c15 with t3|t3|t3|t3|t3|t3|t3|t3
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,36⟩ f.hu
        (mul (mul (raise 13 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 3 t1) (mul t2 t3))) (by decide) rfl
  · exact PairBudget.finish 9 ⟨0,0,0,0,0,28,0,217⟩ f.hu
        (mul (mul (raise 57 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 14 t1) (mul t2 t3))) (by decide) rfl
  · exact PairBudget.finish 4 ⟨0,0,0,0,0,11,0,74⟩ f.hu
        (mul (mul (raise 25 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 6 t1) (mul t2 (raise 2 t3)))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,38⟩ f.hu
        (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul (raise 2 t0) (mul (raise 3 t1) t3))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,75⟩ f.hu
        (mul (mul (raise 19 f.v1) (mul (raise 5 f.v12) (raise 2 t0))) (mul (raise 3 t1) (mul t2 t3))) (by decide) rfl
  · exact PairBudget.finish 10 ⟨0,0,0,0,0,33,0,256⟩ f.hu
        (mul (mul (raise 63 f.v1) (mul (raise 14 f.v12) (raise 7 t0))) (mul (raise 14 t1) (mul t2 t3))) (by decide) rfl
  · exact PairBudget.finish 6 ⟨0,0,0,0,0,21,0,152⟩ f.hu
        (mul (mul (raise 37 f.v1) (mul (raise 8 f.v12) (raise 5 t0))) (mul (raise 6 t1) (mul t2 (raise 2 t3)))) (by decide) rfl
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,77⟩ f.hu
        (mul (mul (raise 18 f.v1) (raise 3 f.v12)) (mul (raise 3 t0) (mul (raise 3 t1) t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step1 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t3|t3|t3
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,56⟩ f.hu
        (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul t0 (mul (raise 2 t2) t3))) (by decide) rfl
  · rcases f.c15 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,30⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,25,0,211⟩ f.hu
          (mul (mul (raise 56 f.v1) (mul (raise 14 f.v12) (raise 5 t0))) (mul (raise 14 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,34⟩ f.hu
          (mul (mul (raise 12 f.v1) (mul (raise 4 f.v12) t0)) (mul (raise 3 t1) (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,38⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul (raise 2 t0) (mul (raise 3 t1) t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,69⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 10 ⟨0,0,0,0,0,30,0,250⟩ f.hu
          (mul (mul (raise 62 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 14 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,73⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 4 f.v12) (raise 2 t0))) (mul (raise 3 t1) (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,77⟩ f.hu
          (mul (mul (raise 18 f.v1) (raise 3 f.v12)) (mul (raise 3 t0) (mul (raise 3 t1) t4))) (by decide) rfl
  · rcases f.c8 with t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,34,0,200⟩ f.hu
          (mul (mul (raise 43 f.v1) (mul (raise 10 f.v12) (raise 5 t0))) (mul (raise 7 t2) (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 10 ⟨0,0,0,0,0,48,0,286⟩ f.hu
          (mul (mul (raise 61 f.v1) (mul (raise 14 f.v12) (raise 7 t0))) (mul (raise 10 t2) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 59 ⟨0,0,0,0,0,295,0,1766⟩ f.hu
          (mul (mul (raise 363 f.v1) (mul (raise 76 f.v12) (raise 45 t0))) (mul (raise 60 t2) (mul (raise 5 t3) (raise 3 t4)))) (by decide) rfl
    · exact PairBudget.finish 10 ⟨0,0,0,0,0,47,0,286⟩ f.hu
          (mul (mul (raise 60 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 9 t2) (mul t3 (raise 3 t4)))) (by decide) rfl
    · exact PairBudget.finish 19 ⟨0,0,0,0,0,89,0,544⟩ f.hu
          (mul (mul (raise 114 f.v1) (mul (raise 26 f.v12) (raise 12 t0))) (mul (raise 18 t2) (mul (raise 4 t3) (raise 3 t4)))) (by decide) rfl
    · exact PairBudget.finish 16 ⟨0,0,0,0,0,80,0,484⟩ f.hu
          (mul (mul (raise 98 f.v1) (mul (raise 20 f.v12) (raise 12 t0))) (mul (raise 16 t2) (mul t3 t4))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step2 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t3|t3|t3
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,71⟩ f.hu
        (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 3 t1) (mul t2 (raise 2 t3)))) (by decide) rfl
  · rcases f.c15 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,30⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,25,0,211⟩ f.hu
          (mul (mul (raise 56 f.v1) (mul (raise 14 f.v12) (raise 5 t0))) (mul (raise 14 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,34⟩ f.hu
          (mul (mul (raise 12 f.v1) (mul (raise 4 f.v12) t0)) (mul (raise 3 t1) (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,5,0,38⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul (raise 2 t0) (mul (raise 3 t1) t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,8,0,69⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 10 ⟨0,0,0,0,0,30,0,250⟩ f.hu
          (mul (mul (raise 62 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 14 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,73⟩ f.hu
          (mul (mul (raise 18 f.v1) (mul (raise 4 f.v12) (raise 2 t0))) (mul (raise 3 t1) (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,10,0,77⟩ f.hu
          (mul (mul (raise 18 f.v1) (raise 3 f.v12)) (mul (raise 3 t0) (mul (raise 3 t1) t4))) (by decide) rfl
  · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,131⟩ f.hu
        (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 3 t0))) (mul (raise 3 t1) (mul (raise 3 t2) (raise 2 t3)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step3 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t3 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c10 with t4|t4
  · rcases f.c6 with t5|t5|t5
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,48⟩ f.hu
          (mul (mul (raise 12 f.v1) (mul (raise 3 f.v12) t0)) (mul (raise 2 t3) (mul (raise 2 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,122⟩ f.hu
          (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 3 t0))) (mul (raise 7 t3) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,122⟩ f.hu
          (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 3 t0))) (mul (raise 3 t3) (mul (raise 6 t4) (raise 2 t5)))) (by decide) rfl
  · rcases f.c5 with t5|t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,30,0,158⟩ f.hu
          (mul (mul (raise 39 f.v1) (mul (raise 8 f.v12) (raise 4 f.v18))) (mul (raise 7 t0) (mul (raise 5 t4) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨0,0,0,0,0,57,0,314⟩ f.hu
          (mul (mul (raise 75 f.v1) (mul (raise 14 f.v12) (raise 4 f.v18))) (mul (raise 13 t0) (mul (raise 14 t4) (raise 3 t5)))) (by decide) rfl
    · rcases f.c6 with t6|t6|t6
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,56⟩ f.hu
            (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul t0 (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,18,0,108⟩ f.hu
            (mul (mul (raise 24 f.v1) (mul (raise 5 f.v12) (raise 3 t0))) (mul (raise 3 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · rcases f.c8 with t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 7 ⟨0,0,0,0,0,34,0,200⟩ f.hu
              (mul (mul (raise 43 f.v1) (mul (raise 10 f.v12) (raise 5 t0))) (mul (raise 7 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 10 ⟨0,0,0,0,0,48,0,286⟩ f.hu
              (mul (mul (raise 61 f.v1) (mul (raise 14 f.v12) (raise 7 t0))) (mul (raise 10 t5) (mul (raise 2 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 59 ⟨0,0,0,0,0,295,0,1766⟩ f.hu
              (mul (mul (raise 363 f.v1) (mul (raise 76 f.v12) (raise 45 t0))) (mul (raise 60 t5) (mul (raise 5 t6) (raise 3 t7)))) (by decide) rfl
        · exact PairBudget.finish 10 ⟨0,0,0,0,0,47,0,286⟩ f.hu
              (mul (mul (raise 60 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 9 t5) (mul t6 (raise 3 t7)))) (by decide) rfl
        · exact PairBudget.finish 19 ⟨0,0,0,0,0,89,0,544⟩ f.hu
              (mul (mul (raise 114 f.v1) (mul (raise 26 f.v12) (raise 12 t0))) (mul (raise 18 t5) (mul (raise 4 t6) (raise 3 t7)))) (by decide) rfl
        · exact PairBudget.finish 16 ⟨0,0,0,0,0,80,0,484⟩ f.hu
              (mul (mul (raise 98 f.v1) (mul (raise 20 f.v12) (raise 12 t0))) (mul (raise 16 t5) (mul t6 t7))) (by decide) rfl
    · rcases f.c6 with t6|t6|t6
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,27,0,160⟩ f.hu
            (mul (mul (raise 36 f.v1) (mul (raise 7 f.v12) (raise 5 t0))) (mul (raise 6 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 8 ⟨0,0,0,0,0,36,0,212⟩ f.hu
            (mul (mul (raise 48 f.v1) (mul (raise 9 f.v12) (raise 7 t0))) (mul (raise 9 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,190⟩ f.hu
            (mul (mul (raise 42 f.v1) (mul (raise 8 f.v12) (raise 6 t0))) (mul (raise 6 t4) (mul (raise 3 t5) t6))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step4 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,0,1,1,9⟩)
    (t3 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,1,0,0,0,1,0,4⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c17 with t4|t4|t4|t4|t4|t4
  · exact PairBudget.finish 73 ⟨0,0,9,123,0,0,0,0⟩ f.hu
        (mul (mul (raise 452 f.v1) (mul (raise 199 f.v12) (raise 68 t0))) (mul (raise 78 t2) (mul (raise 166 t3) (raise 121 t4)))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,4,0,0,1,4⟩ f.hu
        (mul (mul (raise 41 f.v1) (raise 16 f.v12)) (mul (raise 8 t0) (mul (raise 15 t2) (raise 10 t4)))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,14⟩ f.hu
        (mul (mul (raise 6 f.v1) (raise 2 f.v12)) (mul t0 (mul (raise 3 t3) t4))) (by decide) rfl
  · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,48⟩ f.hu
        (mul (mul (raise 12 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul t2 (mul (raise 2 t3) t4))) (by decide) rfl
  · rcases f.c18 with t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,15,0,130⟩ f.hu
          (mul (mul (raise 35 f.v1) (mul (raise 7 f.v12) (raise 5 t0))) (mul (raise 5 t2) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
    · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
      · exact PairBudget.finish 2 ⟨0,0,0,1,0,4,0,13⟩ f.hu
            (mul (mul (raise 3 f.v0) (raise 14 f.v1)) (mul (raise 8 f.v12) (mul (raise 3 t4) (raise 4 t6)))) (by decide) rfl
      · exact PairBudget.finish 18 ⟨0,11,0,0,0,0,0,67⟩ f.hu
            (mul (mul (raise 9 f.v0) (mul (raise 95 f.v1) (raise 62 f.v12))) (mul (raise 19 t4) (mul (raise 31 t5) (raise 26 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,3⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) f.v19)) (mul (raise 2 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,1,0,8⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) t0)) (mul t4 (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,37⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 4 f.v12) (raise 2 f.v19))) (mul (raise 3 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,27⟩ f.hu
            (mul (mul (raise 3 f.v0) (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,51⟩ f.hu
            (mul (mul (raise 19 f.v1) (mul (raise 8 f.v12) (raise 7 f.v19))) (mul (raise 6 t4) (mul (raise 2 t5) (raise 4 t6)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,47⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul t4 (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,39⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul (raise 2 t2) (mul t4 t5))) (by decide) rfl
  · rcases f.c6 with t5|t5|t5
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,13,0,124⟩ f.hu
          (mul (mul (raise 34 f.v1) (mul (raise 9 f.v12) (raise 3 t0))) (mul (raise 12 t3) (mul (raise 2 t4) (raise 5 t5)))) (by decide) rfl
    · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul (raise 3 t3) (mul t5 (raise 2 t6)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,1,17⟩ f.hu
            (mul (mul (raise 10 f.v1) (mul (raise 2 f.v3) (raise 5 f.v12))) (mul (raise 2 t4) (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,1⟩ f.hu
            (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul t4 (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 32 ⟨0,0,0,5,0,22,0,0⟩ f.hu
            (mul (mul (raise 155 f.v1) (mul (raise 64 f.v12) (raise 47 t0))) (mul (raise 32 t4) (mul (raise 22 t5) (raise 47 t6)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,36⟩ f.hu
            (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul t4 (mul (raise 3 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,6,0,59⟩ f.hu
            (mul (mul (raise 21 f.v1) (mul (raise 8 f.v12) f.v19)) (mul (raise 4 t4) (mul (raise 6 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,49⟩ f.hu
            (mul (mul (raise 19 f.v1) (mul (raise 8 f.v12) (raise 3 f.v19))) (mul (raise 2 t4) (mul (raise 6 t5) (raise 4 t6)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,44⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) (raise 2 t0))) (mul t4 (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 14 ⟨0,0,0,0,0,37,0,326⟩ f.hu
          (mul (mul (raise 81 f.v1) (mul (raise 16 f.v12) (raise 12 t0))) (mul (raise 33 t3) (mul (raise 3 t4) (raise 5 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step5 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c2 with t3|t3
  · rcases f.c10 with t4|t4
    · rcases f.c6 with t5|t5|t5
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,48⟩ f.hu
            (mul (mul (raise 12 f.v1) (mul (raise 3 f.v12) t0)) (mul (raise 2 t3) (mul (raise 2 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,122⟩ f.hu
            (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 3 t0))) (mul (raise 7 t3) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,122⟩ f.hu
            (mul (mul (raise 30 f.v1) (mul (raise 7 f.v12) (raise 3 t0))) (mul (raise 3 t3) (mul (raise 6 t4) (raise 2 t5)))) (by decide) rfl
    · rcases f.c9 with t5|t5|t5|t5
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,84⟩ f.hu
            (mul (mul (raise 20 f.v1) (mul (raise 3 f.v12) (raise 3 f.v18))) (mul (raise 4 t0) (mul (raise 2 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,42⟩ f.hu
            (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul (raise 2 t0) (mul (raise 3 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,30,0,182⟩ f.hu
            (mul (mul (raise 39 f.v1) (mul (raise 5 f.v12) (raise 4 f.v18))) (mul (raise 7 t0) (mul (raise 2 t4) (raise 3 t5)))) (by decide) rfl
      · rcases f.c5 with t6|t6|t6|t6
        · exact PairBudget.finish 14 ⟨0,0,0,0,0,66,0,338⟩ f.hu
              (mul (mul (raise 85 f.v1) (mul (raise 20 f.v12) (raise 13 t0))) (mul (raise 15 t4) (mul (raise 4 t5) (raise 5 t6)))) (by decide) rfl
        · exact PairBudget.finish 24 ⟨0,0,0,0,0,111,0,598⟩ f.hu
              (mul (mul (raise 145 f.v1) (mul (raise 30 f.v12) (raise 23 t0))) (mul (raise 30 t4) (mul (raise 4 t5) (raise 5 t6)))) (by decide) rfl
        · rcases f.c6 with t7|t7|t7
          · exact PairBudget.finish 2 ⟨0,0,0,0,0,9,0,56⟩ f.hu
                (mul (mul (raise 12 f.v1) (raise 3 f.v12)) (mul t0 (mul (raise 2 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,18,0,108⟩ f.hu
                (mul (mul (raise 24 f.v1) (mul (raise 5 f.v12) (raise 3 t0))) (mul (raise 3 t4) (mul (raise 2 t6) t7))) (by decide) rfl
          · rcases f.c8 with t8|t8|t8|t8|t8|t8
            · exact PairBudget.finish 7 ⟨0,0,0,0,0,34,0,200⟩ f.hu
                  (mul (mul (raise 43 f.v1) (mul (raise 10 f.v12) (raise 5 t0))) (mul (raise 7 t6) (mul t7 t8))) (by decide) rfl
            · exact PairBudget.finish 10 ⟨0,0,0,0,0,48,0,286⟩ f.hu
                  (mul (mul (raise 61 f.v1) (mul (raise 14 f.v12) (raise 7 t0))) (mul (raise 10 t6) (mul (raise 2 t7) t8))) (by decide) rfl
            · exact PairBudget.finish 59 ⟨0,0,0,0,0,295,0,1766⟩ f.hu
                  (mul (mul (raise 363 f.v1) (mul (raise 76 f.v12) (raise 45 t0))) (mul (raise 60 t6) (mul (raise 5 t7) (raise 3 t8)))) (by decide) rfl
            · exact PairBudget.finish 10 ⟨0,0,0,0,0,47,0,286⟩ f.hu
                  (mul (mul (raise 60 f.v1) (mul (raise 14 f.v12) (raise 6 t0))) (mul (raise 9 t6) (mul t7 (raise 3 t8)))) (by decide) rfl
            · exact PairBudget.finish 19 ⟨0,0,0,0,0,89,0,544⟩ f.hu
                  (mul (mul (raise 114 f.v1) (mul (raise 26 f.v12) (raise 12 t0))) (mul (raise 18 t6) (mul (raise 4 t7) (raise 3 t8)))) (by decide) rfl
            · exact PairBudget.finish 16 ⟨0,0,0,0,0,80,0,484⟩ f.hu
                  (mul (mul (raise 98 f.v1) (mul (raise 20 f.v12) (raise 12 t0))) (mul (raise 16 t6) (mul t7 t8))) (by decide) rfl
        · rcases f.c6 with t7|t7|t7
          · exact PairBudget.finish 6 ⟨0,0,0,0,0,27,0,160⟩ f.hu
                (mul (mul (raise 36 f.v1) (mul (raise 7 f.v12) (raise 5 t0))) (mul (raise 6 t4) (mul (raise 2 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 8 ⟨0,0,0,0,0,36,0,212⟩ f.hu
                (mul (mul (raise 48 f.v1) (mul (raise 9 f.v12) (raise 7 t0))) (mul (raise 9 t4) (mul (raise 2 t6) t7))) (by decide) rfl
          · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,190⟩ f.hu
                (mul (mul (raise 42 f.v1) (mul (raise 8 f.v12) (raise 6 t0))) (mul (raise 6 t4) (mul (raise 3 t6) t7))) (by decide) rfl
  · rcases f.c6 with t4|t4|t4
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,11,0,120⟩ f.hu
          (mul (mul (raise 34 f.v1) (mul (raise 9 f.v12) (raise 3 t0))) (mul (raise 2 t2) (mul (raise 14 t3) (raise 5 t4)))) (by decide) rfl
    · rcases f.c15 with t5|t5|t5|t5|t5|t5|t5|t5
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
            (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul (raise 3 t3) (mul t4 (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 17 ⟨2,0,0,0,0,0,0,140⟩ f.hu
            (mul (mul (raise 90 f.v1) (mul (raise 40 f.v12) (raise 20 t2))) (mul (raise 15 t3) (mul (raise 29 t4) (raise 6 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,6⟩ f.hu
            (mul (mul (raise 16 f.v1) (mul (raise 8 f.v12) (raise 2 t0))) (mul (mul (raise 2 t2) (raise 5 t3)) (mul (raise 3 t4) (raise 4 t5)))) (by decide) rfl
      · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,3⟩ f.hu
            (mul (mul (raise 5 f.v1) (mul (raise 2 f.v12) t0)) (mul (mul t2 t3) (mul t4 t5))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,34⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 4 f.v12) t2)) (mul t3 (mul (raise 3 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,4,0,80⟩ f.hu
            (mul (mul (raise 32 f.v1) (mul (raise 12 f.v12) (raise 6 t2))) (mul (raise 4 t3) (mul (raise 10 t4) t5))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,4,0,66⟩ f.hu
            (mul (mul (raise 26 f.v1) (mul (raise 10 f.v12) (raise 4 t2))) (mul t3 (mul (raise 9 t4) (raise 2 t5)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,32⟩ f.hu
            (mul (mul (raise 15 f.v1) (raise 6 f.v12)) (mul (raise 3 t2) (mul (raise 6 t4) t5))) (by decide) rfl
    · exact PairBudget.finish 14 ⟨0,0,0,0,0,34,0,320⟩ f.hu
          (mul (mul (raise 81 f.v1) (mul (raise 16 f.v12) (raise 12 t0))) (mul (raise 3 t2) (mul (raise 36 t3) (raise 5 t4)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step6 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t3|t3|t3
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,72⟩ f.hu
        (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 4 t1) (mul t2 t3))) (by decide) rfl
  · rcases f.c15 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,30⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,0,0,40⟩ f.hu
          (mul (mul (raise 16 f.v1) (mul (raise 4 f.v3) f.v8)) (mul (mul (raise 5 f.v12) f.v19) (mul (raise 5 t1) (raise 5 t4)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,9⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 6 f.v12) f.v19)) (mul (raise 4 t1) (mul (raise 2 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,18⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t1 t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,1,0,7,0,61⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 6 f.v12)) (mul (raise 4 t3) (raise 3 t4))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,6,0,73⟩ f.hu
          (mul (mul (raise 23 f.v1) (mul (raise 8 f.v12) (raise 3 f.v19))) (mul (raise 8 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨2,0,0,0,0,4,0,105⟩ f.hu
          (mul (mul (raise 49 f.v1) (raise 24 f.v12)) (mul (raise 19 f.v19) (mul (raise 16 t3) (raise 24 t4)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t4))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,23,0,175⟩ f.hu
        (mul (mul (raise 42 f.v1) (mul (raise 11 f.v12) (raise 3 t0))) (mul (raise 9 t1) (mul (raise 3 t2) t3))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step7 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t3|t3|t3
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,26⟩ f.hu
        (mul (mul f.v0 (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t2 t3))) (by decide) rfl
  · rcases f.c15 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,30⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,35,0,322⟩ f.hu
          (mul (mul (raise 77 f.v1) (mul (raise 18 f.v12) (raise 5 t0))) (mul (raise 18 t1) (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,5,0,48⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t1) (mul (raise 2 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,18⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t1 t4))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,118⟩ f.hu
          (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t1) (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,21,0,190⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 8 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,53⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) t0)) (mul t1 (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t4))) (by decide) rfl
  · rcases f.c8 with t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 29 ⟨0,0,0,0,0,133,0,830⟩ f.hu
          (mul (mul (raise 171 f.v1) (mul (raise 40 f.v12) (raise 15 t0))) (mul (raise 24 t2) (mul (raise 2 t3) (raise 12 t4)))) (by decide) rfl
    · exact PairBudget.finish 43 ⟨0,0,0,0,0,191,0,1234⟩ f.hu
          (mul (mul (raise 249 f.v1) (mul (raise 56 f.v12) (raise 21 t0))) (mul (raise 36 t2) (mul (raise 10 t3) (raise 12 t4)))) (by decide) rfl
    · exact PairBudget.finish 11 ⟨0,0,0,0,0,55,0,354⟩ f.hu
          (mul (mul (raise 10 f.v0) (mul (raise 67 f.v1) (raise 14 f.v12))) (mul (raise 5 t0) (mul (raise 10 t2) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,13,0,86⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t0 (mul (raise 2 t2) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 8 ⟨0,0,0,0,0,34,0,230⟩ f.hu
          (mul (mul (raise 45 f.v1) (mul (raise 10 f.v12) (raise 3 t0))) (mul (raise 6 t2) (mul (raise 2 t3) (raise 3 t4)))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,45,0,294⟩ f.hu
          (mul (mul (raise 12 f.v0) (mul (raise 55 f.v1) (raise 12 f.v12))) (mul (raise 3 t0) (mul (raise 8 t2) (raise 2 t4)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step8 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t1 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,9⟩)
    (t2 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t3|t3|t3
  · exact PairBudget.finish 5 ⟨0,0,0,0,0,15,0,122⟩ f.hu
        (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t1) (mul (raise 2 t2) (raise 4 t3)))) (by decide) rfl
  · rcases f.c15 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,30⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,35,0,322⟩ f.hu
          (mul (mul (raise 77 f.v1) (mul (raise 18 f.v12) (raise 5 t0))) (mul (raise 18 t1) (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,5,0,48⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t1) (mul (raise 2 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,2,0,18⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t1 t4))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,118⟩ f.hu
          (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t1) (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,21,0,190⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 8 t1) (mul (raise 2 t3) t4))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,53⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) t0)) (mul t1 (mul t3 t4))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t4))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,202⟩ f.hu
        (mul (mul (raise 39 f.v1) (raise 8 f.v12)) (mul (raise 3 t0) (mul (raise 6 t2) (raise 4 t3)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step9 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 4 ⟨0,0,0,0,0,16,0,102⟩ f.hu
        (mul (mul (raise 4 f.v0) (mul (raise 25 f.v1) (raise 9 f.v12))) (mul (raise 6 t3) (mul t4 (raise 3 t5)))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 34 ⟨19,0,0,0,0,0,0,145⟩ f.hu
          (mul (mul (raise 180 f.v1) (mul (raise 95 f.v12) (raise 40 t2))) (mul (raise 15 t3) (mul (raise 58 t5) (raise 27 t6)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨1,0,0,0,0,0,0,1⟩ f.hu
          (mul (mul (raise 36 f.v1) (mul (raise 23 f.v12) (raise 4 t2))) (mul (raise 6 t3) (mul (raise 13 t5) (raise 9 t6)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,11⟩ f.hu
          (mul (mul (raise 10 f.v1) (mul (raise 5 f.v12) (raise 2 t2))) (mul t3 (mul (raise 4 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,1,0,7,0,61⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 6 f.v12)) (mul (raise 4 t5) (raise 3 t6))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,4,0,4,0,76⟩ f.hu
          (mul (mul (raise 32 f.v1) (raise 12 f.v12)) (mul (raise 6 t2) (mul (raise 10 t5) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨0,0,0,1,0,10,0,157⟩ f.hu
          (mul (mul (raise 62 f.v1) (raise 24 f.v12)) (mul (raise 9 t2) (mul (raise 22 t5) (raise 6 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,32⟩ f.hu
          (mul (mul (raise 15 f.v1) (raise 6 f.v12)) (mul (raise 3 t2) (mul (raise 6 t5) t6))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,202⟩ f.hu
        (mul (mul (raise 42 f.v1) (mul (raise 11 f.v12) (raise 3 t0))) (mul (raise 9 t3) (mul (raise 3 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step10 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,26⟩ f.hu
        (mul (mul f.v0 (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t4 t5))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 34 ⟨19,0,0,0,0,0,0,145⟩ f.hu
          (mul (mul (raise 180 f.v1) (mul (raise 95 f.v12) (raise 40 t2))) (mul (raise 15 t3) (mul (raise 58 t5) (raise 27 t6)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨1,0,0,0,0,0,0,1⟩ f.hu
          (mul (mul (raise 36 f.v1) (mul (raise 23 f.v12) (raise 4 t2))) (mul (raise 6 t3) (mul (raise 13 t5) (raise 9 t6)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,11⟩ f.hu
          (mul (mul (raise 10 f.v1) (mul (raise 5 f.v12) (raise 2 t2))) (mul t3 (mul (raise 4 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,1,0,7,0,61⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 6 f.v12)) (mul (raise 4 t5) (raise 3 t6))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,4,0,4,0,76⟩ f.hu
          (mul (mul (raise 32 f.v1) (raise 12 f.v12)) (mul (raise 6 t2) (mul (raise 10 t5) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨0,0,0,1,0,10,0,157⟩ f.hu
          (mul (mul (raise 62 f.v1) (raise 24 f.v12)) (mul (raise 9 t2) (mul (raise 22 t5) (raise 6 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,32⟩ f.hu
          (mul (mul (raise 15 f.v1) (raise 6 f.v12)) (mul (raise 3 t2) (mul (raise 6 t5) t6))) (by decide) rfl
  · rcases f.c8 with t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 29 ⟨0,0,0,0,0,133,0,830⟩ f.hu
          (mul (mul (raise 171 f.v1) (mul (raise 40 f.v12) (raise 15 t0))) (mul (raise 24 t4) (mul (raise 2 t5) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 43 ⟨0,0,0,0,0,191,0,1234⟩ f.hu
          (mul (mul (raise 249 f.v1) (mul (raise 56 f.v12) (raise 21 t0))) (mul (raise 36 t4) (mul (raise 10 t5) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 11 ⟨0,0,0,0,0,55,0,354⟩ f.hu
          (mul (mul (raise 10 f.v0) (mul (raise 67 f.v1) (raise 14 f.v12))) (mul (raise 5 t0) (mul (raise 10 t4) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,13,0,86⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t0 (mul (raise 2 t4) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 8 ⟨0,0,0,0,0,34,0,230⟩ f.hu
          (mul (mul (raise 45 f.v1) (mul (raise 10 f.v12) (raise 3 t0))) (mul (raise 6 t4) (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,45,0,294⟩ f.hu
          (mul (mul (raise 12 f.v0) (mul (raise 55 f.v1) (raise 12 f.v12))) (mul (raise 3 t0) (mul (raise 8 t4) (raise 2 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step11 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨1,0,0,0,0,0,2,9⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,76⟩ f.hu
        (mul (mul (raise 2 f.v0) (mul (raise 18 f.v1) (raise 6 f.v12))) (mul (raise 3 t3) (mul t4 (raise 3 t5)))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 34 ⟨19,0,0,0,0,0,0,145⟩ f.hu
          (mul (mul (raise 180 f.v1) (mul (raise 95 f.v12) (raise 40 t2))) (mul (raise 15 t3) (mul (raise 58 t5) (raise 27 t6)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨1,0,0,0,0,0,0,1⟩ f.hu
          (mul (mul (raise 36 f.v1) (mul (raise 23 f.v12) (raise 4 t2))) (mul (raise 6 t3) (mul (raise 13 t5) (raise 9 t6)))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,11⟩ f.hu
          (mul (mul (raise 10 f.v1) (mul (raise 5 f.v12) (raise 2 t2))) (mul t3 (mul (raise 4 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,1,0,7,0,61⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 6 f.v12)) (mul (raise 4 t5) (raise 3 t6))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,4,0,4,0,76⟩ f.hu
          (mul (mul (raise 32 f.v1) (raise 12 f.v12)) (mul (raise 6 t2) (mul (raise 10 t5) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨0,0,0,1,0,10,0,157⟩ f.hu
          (mul (mul (raise 62 f.v1) (raise 24 f.v12)) (mul (raise 9 t2) (mul (raise 22 t5) (raise 6 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,32⟩ f.hu
          (mul (mul (raise 15 f.v1) (raise 6 f.v12)) (mul (raise 3 t2) (mul (raise 6 t5) t6))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,202⟩ f.hu
        (mul (mul (raise 39 f.v1) (raise 8 f.v12)) (mul (raise 3 t0) (mul (raise 6 t4) (raise 4 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step12 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,1,1,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 3 ⟨0,0,0,0,0,13,0,84⟩ f.hu
        (mul (mul (raise 18 f.v1) (mul (raise 5 f.v12) t0)) (mul (raise 4 t3) (mul t4 t5))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 8 ⟨0,0,0,0,0,0,0,95⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 14 f.v3) (raise 6 f.v8))) (mul (mul (raise 10 f.v12) f.v19) (mul (raise 10 t3) (raise 20 t6)))) (by decide) rfl
    · exact PairBudget.finish 71 ⟨0,0,0,0,0,37,0,0⟩ f.hu
          (mul (mul (raise 359 f.v1) (mul (raise 21 f.v3) (raise 255 f.v12))) (mul (mul (raise 25 f.v19) (raise 121 t3)) (mul (raise 92 t5) (raise 134 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,21⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t3 t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,1,0,7,0,61⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 6 f.v12)) (mul (raise 4 t5) (raise 3 t6))) (by decide) rfl
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,14,0,97⟩ f.hu
          (mul (mul (raise 23 f.v1) (mul (raise 8 f.v12) (raise 3 f.v19))) (mul (raise 8 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 12 ⟨2,0,0,0,0,4,0,105⟩ f.hu
          (mul (mul (raise 49 f.v1) (raise 24 f.v12)) (mul (raise 19 f.v19) (mul (raise 16 t5) (raise 24 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t6))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,32,0,202⟩ f.hu
        (mul (mul (raise 42 f.v1) (mul (raise 11 f.v12) (raise 3 t0))) (mul (raise 9 t3) (mul (raise 3 t4) t5))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step13 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,4,0,26⟩ f.hu
        (mul (mul f.v0 (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t4 t5))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,53,0,376⟩ f.hu
          (mul (mul (raise 77 f.v1) (mul (raise 18 f.v12) (raise 5 t0))) (mul (raise 18 t3) (mul (raise 4 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,60⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t3) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,21⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t3 t6))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,130⟩ f.hu
          (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t3) (mul (raise 4 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,214⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 8 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,56⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) t0)) (mul t3 (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t6))) (by decide) rfl
  · rcases f.c8 with t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 29 ⟨0,0,0,0,0,133,0,830⟩ f.hu
          (mul (mul (raise 171 f.v1) (mul (raise 40 f.v12) (raise 15 t0))) (mul (raise 24 t4) (mul (raise 2 t5) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 43 ⟨0,0,0,0,0,191,0,1234⟩ f.hu
          (mul (mul (raise 249 f.v1) (mul (raise 56 f.v12) (raise 21 t0))) (mul (raise 36 t4) (mul (raise 10 t5) (raise 12 t6)))) (by decide) rfl
    · exact PairBudget.finish 11 ⟨0,0,0,0,0,55,0,354⟩ f.hu
          (mul (mul (raise 10 f.v0) (mul (raise 67 f.v1) (raise 14 f.v12))) (mul (raise 5 t0) (mul (raise 10 t4) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,13,0,86⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t0 (mul (raise 2 t4) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 8 ⟨0,0,0,0,0,34,0,230⟩ f.hu
          (mul (mul (raise 45 f.v1) (mul (raise 10 f.v12) (raise 3 t0))) (mul (raise 6 t4) (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,45,0,294⟩ f.hu
          (mul (mul (raise 12 f.v0) (mul (raise 55 f.v1) (raise 12 f.v12))) (mul (raise 3 t0) (mul (raise 8 t4) (raise 2 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step14 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,6⟩)
    (t4 : cmp u ⟨1,0,0,6,0,0,0,0⟩ ⟨0,4,0,0,0,1,0,8⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c6 with t5|t5|t5
  · exact PairBudget.finish 5 ⟨0,0,0,0,0,19,0,134⟩ f.hu
        (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t3) (mul (raise 2 t4) (raise 4 t5)))) (by decide) rfl
  · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,6,0,39⟩ f.hu
          (mul (mul (raise 12 f.v1) (raise 5 f.v12)) (mul (raise 3 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 13 ⟨0,0,0,0,0,53,0,376⟩ f.hu
          (mul (mul (raise 77 f.v1) (mul (raise 18 f.v12) (raise 5 t0))) (mul (raise 18 t3) (mul (raise 4 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,60⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t3) (mul (raise 2 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,21⟩ f.hu
          (mul (mul (raise 5 f.v1) f.v12) (mul t0 (mul t3 t6))) (by decide) rfl
    · exact PairBudget.finish 5 ⟨0,0,0,0,0,17,0,130⟩ f.hu
          (mul (mul (raise 29 f.v1) (mul (raise 8 f.v12) t0)) (mul (raise 4 t3) (mul (raise 4 t5) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,214⟩ f.hu
          (mul (mul (raise 41 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 8 t3) (mul (raise 2 t5) t6))) (by decide) rfl
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,56⟩ f.hu
          (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) t0)) (mul t3 (mul t5 t6))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
          (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t6))) (by decide) rfl
  · exact PairBudget.finish 7 ⟨0,0,0,0,0,29,0,202⟩ f.hu
        (mul (mul (raise 39 f.v1) (raise 8 f.v12)) (mul (raise 3 t0) (mul (raise 6 t4) (raise 4 t5)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step15 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩)
    (t2 : cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,0,1,1,9⟩)
    (t3 : cmp u ⟨1,0,0,4,0,0,0,0⟩ ⟨0,3,0,0,0,1,0,6⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c2 with t4|t4
  · rcases f.c6 with t5|t5|t5
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,104⟩ f.hu
          (mul (mul (raise 23 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t3) (mul (raise 3 t4) (raise 3 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,78⟩ f.hu
          (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) t0)) (mul (raise 2 t3) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,82⟩ f.hu
          (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t0 (mul (raise 4 t3) (raise 2 t5)))) (by decide) rfl
  · rcases f.c17 with t5|t5|t5|t5|t5|t5
    · exact PairBudget.finish 15 ⟨0,0,0,0,0,37,0,358⟩ f.hu
          (mul (mul (raise 83 f.v1) (mul (raise 14 f.v12) (raise 11 t0))) (mul (raise 8 t2) (mul (raise 24 t4) (raise 6 t5)))) (by decide) rfl
    · exact PairBudget.finish 9 ⟨0,0,0,0,0,17,0,170⟩ f.hu
          (mul (mul (raise 49 f.v1) (mul (raise 10 f.v12) (raise 7 t0))) (mul (raise 10 t2) (mul (raise 6 t4) (raise 6 t5)))) (by decide) rfl
    · rcases f.c6 with t6|t6|t6
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,40⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 3 f.v12) t0)) (mul (raise 5 t4) (mul t5 t6))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,28⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 4 f.v12) t0)) (mul (raise 5 t4) (mul (raise 2 t5) t6))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,134⟩ f.hu
            (mul (mul (raise 27 f.v1) (raise 4 f.v12)) (mul (raise 3 t0) (mul (raise 12 t4) (raise 2 t6)))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,20,0,176⟩ f.hu
          (mul (mul (raise 34 f.v1) (mul (raise 4 f.v12) (raise 4 t0))) (mul t2 (mul (raise 6 t4) (raise 3 t5)))) (by decide) rfl
    · rcases f.c18 with t6|t6|t6
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,25,0,235⟩ f.hu
            (mul (mul (raise 50 f.v1) (mul (raise 8 f.v12) (raise 5 t0))) (mul (raise 5 t2) (mul (raise 6 t5) (raise 3 t6)))) (by decide) rfl
      · rcases f.c15 with t7|t7|t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 2 ⟨0,0,0,1,0,4,0,13⟩ f.hu
              (mul (mul (raise 3 f.v0) (raise 14 f.v1)) (mul (raise 8 f.v12) (mul (raise 3 t5) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 18 ⟨0,11,0,0,0,0,0,67⟩ f.hu
              (mul (mul (raise 9 f.v0) (mul (raise 95 f.v1) (raise 62 f.v12))) (mul (raise 19 t5) (mul (raise 31 t6) (raise 26 t7)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,3⟩ f.hu
              (mul (mul (raise 5 f.v1) (mul (raise 3 f.v12) f.v19)) (mul (raise 2 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,3,0,32⟩ f.hu
              (mul (mul (raise 13 f.v1) (mul (raise 4 f.v12) (raise 3 t0))) (mul (raise 2 t5) (mul (raise 2 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,37⟩ f.hu
              (mul (mul (raise 11 f.v1) (mul (raise 4 f.v12) (raise 2 f.v19))) (mul (raise 3 t5) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,3,0,27⟩ f.hu
              (mul (mul (raise 3 f.v0) (raise 6 f.v1)) (mul (raise 2 f.v12) (mul t6 t7))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,51⟩ f.hu
              (mul (mul (raise 19 f.v1) (mul (raise 8 f.v12) (raise 7 f.v19))) (mul (raise 6 t5) (mul (raise 2 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
              (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t7))) (by decide) rfl
      · exact PairBudget.finish 6 ⟨0,0,0,0,0,14,0,149⟩ f.hu
            (mul (mul (raise 31 f.v1) (mul (raise 4 f.v12) (raise 4 t0))) (mul (raise 4 t2) (mul (raise 3 t5) (raise 3 t6)))) (by decide) rfl
    · rcases f.c6 with t6|t6|t6
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,19,0,202⟩ f.hu
            (mul (mul (raise 49 f.v1) (mul (raise 12 f.v12) (raise 3 t0))) (mul (raise 18 t4) (mul (raise 2 t5) (raise 8 t6)))) (by decide) rfl
      · rcases f.c15 with t7|t7|t7|t7|t7|t7|t7|t7
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
              (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul (raise 3 t4) (mul t6 (raise 2 t7)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,1,17⟩ f.hu
              (mul (mul (raise 10 f.v1) (mul (raise 2 f.v3) (raise 5 f.v12))) (mul (raise 2 t5) (mul (raise 2 t6) (raise 3 t7)))) (by decide) rfl
        · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,1⟩ f.hu
              (mul (mul (raise 5 f.v1) (raise 3 f.v12)) (mul t5 (mul (raise 2 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 11 ⟨0,0,0,0,0,3,2,32⟩ f.hu
              (mul (mul (raise 39 f.v1) (raise 10 f.v12)) (mul (raise 19 t0) (mul (raise 4 t5) (raise 26 t7)))) (by decide) rfl
        · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,36⟩ f.hu
              (mul (mul (raise 11 f.v1) (raise 4 f.v12)) (mul t5 (mul (raise 3 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,6,0,59⟩ f.hu
              (mul (mul (raise 21 f.v1) (mul (raise 8 f.v12) f.v19)) (mul (raise 4 t5) (mul (raise 6 t6) t7))) (by decide) rfl
        · exact PairBudget.finish 4 ⟨0,0,0,0,0,4,0,49⟩ f.hu
              (mul (mul (raise 19 f.v1) (mul (raise 8 f.v12) (raise 3 f.v19))) (mul (raise 2 t5) (mul (raise 6 t6) (raise 4 t7)))) (by decide) rfl
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,94⟩ f.hu
              (mul (raise 15 f.v1) (mul (raise 3 t0) (raise 2 t7))) (by decide) rfl
      · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,134⟩ f.hu
            (mul (mul (raise 27 f.v1) (raise 4 f.v12)) (mul (raise 3 t0) (mul (raise 12 t4) (raise 2 t6)))) (by decide) rfl

set_option maxHeartbeats 4000000 in
private lemma step16 (f : Facts u)
    (t0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c31 with t1|t1
  · rcases f.c5 with t2|t2|t2|t2
    · exact PairBudget.finish 2 ⟨0,0,0,0,0,7,0,47⟩ f.hu
          (mul (mul f.v0 (mul (raise 13 f.v1) (raise 4 f.v12))) (mul t0 (mul (raise 3 t1) t2))) (by decide) rfl
    · exact step0 f t0 t1 t2
    · exact step1 f t0 t1 t2
    · exact step2 f t0 t1 t2
  · rcases f.c14 with t2|t2|t2
    · rcases f.c18 with t3|t3|t3
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,15,0,154⟩ f.hu
            (mul (mul (raise 43 f.v1) (mul (raise 10 f.v12) (raise 4 t0))) (mul (raise 4 t1) (mul (raise 9 t2) (raise 2 t3)))) (by decide) rfl
      · exact PairBudget.finish 11 ⟨0,0,0,0,0,21,0,232⟩ f.hu
            (mul (mul (raise 67 f.v1) (mul (raise 16 f.v12) (raise 6 t0))) (mul (raise 4 t1) (mul (raise 17 t2) (raise 4 t3)))) (by decide) rfl
      · exact PairBudget.finish 3 ⟨0,0,0,0,0,5,0,60⟩ f.hu
            (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) (raise 2 t0))) (mul (raise 2 t1) (mul (raise 3 t2) (raise 2 t3)))) (by decide) rfl
    · exact step5 f t0 t2
    · rcases f.c2 with t3|t3
      · exact step3 f t0 t3
      · exact step4 f t0 t2 t3

set_option maxHeartbeats 4000000 in
private lemma step17 (f : Facts u)
    (t0 : cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c31 with t1|t1
  · rcases f.c5 with t2|t2|t2|t2
    · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,74⟩ f.hu
          (mul (mul (raise 2 f.v0) (mul (raise 19 f.v1) (raise 6 f.v12))) (mul t0 (mul (raise 4 t1) (raise 2 t2)))) (by decide) rfl
    · exact step6 f t0 t1 t2
    · exact step7 f t0 t1 t2
    · exact step8 f t0 t1 t2
  · rcases f.c14 with t2|t2|t2
    · rcases f.c18 with t3|t3|t3
      · exact PairBudget.finish 9 ⟨0,0,0,0,0,21,0,226⟩ f.hu
            (mul (mul (raise 53 f.v1) (mul (raise 10 f.v12) (raise 4 t0))) (mul (raise 4 t1) (mul (raise 11 t2) (raise 2 t3)))) (by decide) rfl
      · exact PairBudget.finish 7 ⟨0,0,0,0,0,15,0,170⟩ f.hu
            (mul (mul (raise 41 f.v1) (mul (raise 8 f.v12) (raise 3 t0))) (mul (raise 2 t1) (mul (raise 10 t2) (raise 2 t3)))) (by decide) rfl
      · exact PairBudget.finish 2 ⟨0,0,0,0,0,4,0,48⟩ f.hu
            (mul (mul (raise 11 f.v1) (mul (raise 2 f.v12) t0)) (mul t1 (mul (raise 2 t2) t3))) (by decide) rfl
    · rcases f.c4 with t3|t3
      · rcases f.c5 with t4|t4|t4|t4
        · exact PairBudget.finish 7 ⟨2,0,0,0,0,35,0,174⟩ f.hu
              (mul (mul (raise 43 f.v1) (raise 16 f.v12)) (mul (raise 3 t0) (mul (raise 8 t3) (raise 8 t4)))) (by decide) rfl
        · exact step9 f t0 t2 t3 t4
        · exact step10 f t0 t2 t3 t4
        · exact step11 f t0 t2 t3 t4
      · rcases f.c2 with t4|t4
        · rcases f.c6 with t5|t5|t5
          · exact PairBudget.finish 4 ⟨0,0,0,0,0,13,0,104⟩ f.hu
                (mul (mul (raise 23 f.v1) (mul (raise 6 f.v12) t0)) (mul (raise 4 t3) (mul (raise 3 t4) (raise 3 t5)))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,9,0,78⟩ f.hu
                (mul (mul (raise 17 f.v1) (mul (raise 4 f.v12) t0)) (mul (raise 2 t3) (mul (raise 4 t4) (raise 2 t5)))) (by decide) rfl
          · exact PairBudget.finish 3 ⟨0,0,0,0,0,11,0,82⟩ f.hu
                (mul (mul (raise 17 f.v1) (raise 4 f.v12)) (mul t0 (mul (raise 4 t3) (raise 2 t5)))) (by decide) rfl
        · rcases f.c6 with t5|t5|t5
          · exact PairBudget.finish 9 ⟨0,0,0,0,0,17,0,198⟩ f.hu
                (mul (mul (raise 49 f.v1) (mul (raise 12 f.v12) (raise 3 t0))) (mul (raise 2 t2) (mul (raise 20 t4) (raise 8 t5)))) (by decide) rfl
          · rcases f.c15 with t6|t6|t6|t6|t6|t6|t6|t6
            · exact PairBudget.finish 1 ⟨0,0,0,0,0,0,0,0⟩ f.hu
                  (mul (mul (raise 6 f.v1) (raise 4 f.v12)) (mul (raise 3 t4) (mul t5 (raise 2 t6)))) (by decide) rfl
            · exact PairBudget.finish 17 ⟨2,0,0,0,0,0,0,140⟩ f.hu
                  (mul (mul (raise 90 f.v1) (mul (raise 40 f.v12) (raise 20 t2))) (mul (raise 15 t4) (mul (raise 29 t5) (raise 6 t6)))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,0,0,7⟩ f.hu
                  (mul (mul (raise 10 f.v1) (mul (raise 5 f.v12) t0)) (mul (mul t2 (raise 3 t4)) (mul (raise 2 t5) (raise 3 t6)))) (by decide) rfl
            · exact PairBudget.finish 5 ⟨0,0,0,0,0,0,0,28⟩ f.hu
                  (mul (mul (raise 22 f.v1) (mul (raise 8 f.v12) (raise 4 t0))) (mul (mul (raise 4 t2) (raise 3 t4)) (mul (raise 5 t5) (raise 6 t6)))) (by decide) rfl
            · exact PairBudget.finish 2 ⟨0,0,0,0,0,3,0,34⟩ f.hu
                  (mul (mul (raise 11 f.v1) (mul (raise 4 f.v12) t2)) (mul t4 (mul (raise 3 t5) t6))) (by decide) rfl
            · exact PairBudget.finish 6 ⟨0,0,0,0,0,4,0,80⟩ f.hu
                  (mul (mul (raise 32 f.v1) (mul (raise 12 f.v12) (raise 6 t2))) (mul (raise 4 t4) (mul (raise 10 t5) t6))) (by decide) rfl
            · exact PairBudget.finish 5 ⟨0,0,0,0,0,4,0,66⟩ f.hu
                  (mul (mul (raise 26 f.v1) (mul (raise 10 f.v12) (raise 4 t2))) (mul t4 (mul (raise 9 t5) (raise 2 t6)))) (by decide) rfl
            · exact PairBudget.finish 3 ⟨0,0,0,0,0,1,0,32⟩ f.hu
                  (mul (mul (raise 15 f.v1) (raise 6 f.v12)) (mul (raise 3 t2) (mul (raise 6 t5) t6))) (by decide) rfl
          · exact PairBudget.finish 5 ⟨0,0,0,0,0,13,0,134⟩ f.hu
                (mul (mul (raise 27 f.v1) (raise 4 f.v12)) (mul (raise 3 t0) (mul (raise 12 t4) (raise 2 t5)))) (by decide) rfl
    · rcases f.c4 with t3|t3
      · rcases f.c5 with t4|t4|t4|t4
        · exact PairBudget.finish 3 ⟨0,0,0,0,0,15,0,86⟩ f.hu
              (mul (mul (raise 2 f.v0) (mul (raise 19 f.v1) (raise 6 f.v12))) (mul t0 (mul (raise 4 t3) (raise 2 t4)))) (by decide) rfl
        · exact step12 f t0 t3 t4
        · exact step13 f t0 t3 t4
        · exact step14 f t0 t3 t4
      · exact step15 f t0 t2 t3

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · exact step16 f t0
  · exact step17 f t0

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 4*β ≤ i) (hj0 : 3*β ≤ α) (hj1 : α ≤ 4*β) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u2 : (q^β)^2 ≤ T*2^4 ∨
      (q^β)^2 ≤ b*L*2^4 := by
    have hu := bc_01_1 d.d hr hc d.ht d.h1
    have he : min (i) (min (β*2) (α)) = β*2 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u4 : a*(q^β)^4 ≤ b^2*T*2^6 ∨
      a*(q^β)^4 ≤ b^3*L*2^6 := by
    have hu := bc_01_3 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u5 : a*(q^β)*(q^i) ≤ b^3*T*2^8 ∨
      a*(q^β)*(q^i) ≤ b^4*L*2^8 ∨
      a*(q^β)^6 ≤ b^3*T*2^8 ∨
      a*(q^β)^6 ≤ b^4*L*2^8 := by
    have hu := bc_01_4 d.d hr hc d.hbA d.ht d.h1
    have he : min (β+i) (min (β*6) (min (α+β*3) (α*2))) = min (β+i) (β*6) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u6 : a*(q^α)*(q^β) ≤ b^2*L*T*2^10 ∨
      a*(q^α)*(q^β) ≤ b^3*L^2*2^10 ∨
      a*(q^α)*(q^β) ≤ a*T^2*2^10 := by
    have hu := bc_01_5 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u8 : a*(q^β)*(q^i) ≤ b^3*L*T*2^12 ∨
      a*(q^β)*(q^i) ≤ b^4*L^2*2^12 ∨
      a*(q^β)*(q^i) ≤ a*T^2*2^12 ∨
      a*(q^α)*(q^β)^3 ≤ b^3*L*T*2^12 ∨
      a*(q^α)*(q^β)^3 ≤ b^4*L^2*2^12 ∨
      a*(q^α)*(q^β)^3 ≤ a*T^2*2^12 := by
    have hu := bc_01_7 d.d hr hc d.hbA d.ht d.h1
    have he : min (i*2) (min (β+i) (min (β*7) (min (α+β*3) (α*2)))) = min (β+i) (α+β*3) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u9 : a*(q^i) ≤ b^2*T*2^9 ∨
      a*(q^i) ≤ a*b^3*L*2^9 ∨
      a*(q^β)^5 ≤ b^2*T*2^9 ∨
      a*(q^β)^5 ≤ a*b^3*L*2^9 := by
    have hu := bc_01_8 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (β*5) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u10 : a*(q^β)^4 ≤ b^3*L*2^8 ∨
      a*(q^β)^4 ≤ a*b*T*2^8 := by
    have hu := bc_01_9 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u14 : a*(q^β)^3 ≤ b^2*L^2*2^9 ∨
      a*(q^β)^3 ≤ a*T^2*2^9 ∨
      a*(q^β)^3 ≤ a^2*L*T*2^9 := by
    have hu := bc_01_13 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*3) (α)) = β*3 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u15 : a*(q^i) ≤ b^2*T^2*2^10 ∨
      a*(q^i) ≤ a*b^2*L^2*2^10 ∨
      a*(q^i) ≤ a^2*b*L*T*2^10 ∨
      a*(q^i) ≤ a^4*L^2*2^10 ∨
      a*(q^β)^6 ≤ b^2*T^2*2^10 ∨
      a*(q^β)^6 ≤ a*b^2*L^2*2^10 ∨
      a*(q^β)^6 ≤ a^2*b*L*T*2^10 ∨
      a*(q^β)^6 ≤ a^4*L^2*2^10 := by
    have hu := bc_01_14 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*6) (min (α+β*3) (α*2))) = min (i) (β*6) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u17 : a*(q^i) ≤ b^2*L*T*2^11 ∨
      a*(q^i) ≤ b^3*L^2*2^11 ∨
      a*(q^i) ≤ a*b*T^2*2^11 ∨
      a*(q^β)^5 ≤ b^2*L*T*2^11 ∨
      a*(q^β)^5 ≤ b^3*L^2*2^11 ∨
      a*(q^β)^5 ≤ a*b*T^2*2^11 := by
    have hu := bc_01_16 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (min (α+β*2) (α*2))) = min (i) (β*5) := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_min] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u18 : a*(q^α)*(q^β) ≤ b^2*L*T*2^7 ∨
      a*(q^α)*(q^β) ≤ a*b*T^2*2^7 ∨
      a*(q^α)*(q^β) ≤ a^2*b*L^2*2^7 := by
    have hu := bc_01_17 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = α+β := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have u31 : a*(q^β)^4 ≤ b^2*L*T*2^9 ∨
      a*(q^β)^4 ≤ a*b*T^2*2^9 := by
    have hu := bc_01_30 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*4) (α+β)) = β*4 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 d.v12 d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj1) d.small u2 u4 u5 u6 u8 u9 u10 u14 u15 u17 u18 u31)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0143

namespace stage0144
open PairBudget

private structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,1⟩ ⟨2,0,0,0,0,0,0,0⟩
  v3 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨0,0,0,0,1,0,0,0⟩
  v8 : cmp u ⟨0,4,0,1,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,4⟩
  v12 : cmp u ⟨0,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v18 : cmp u ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩
  c0 : cmp u ⟨3,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,1,0,0,7⟩ ∨
    cmp u ⟨3,0,2,3,0,0,0,0⟩ ⟨0,2,0,0,2,0,0,7⟩
  c18 : cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨0,2,0,0,0,1,1,7⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨1,1,0,0,0,0,2,7⟩ ∨
    cmp u ⟨1,0,0,5,0,0,0,0⟩ ⟨2,1,0,0,0,2,0,7⟩

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma conclude (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨9,2,0,0,2,5,0,40⟩ := by
  rcases f.c0 with t0|t0
  · rcases f.c18 with t1|t1|t1
    · exact PairBudget.finish 4 ⟨0,0,0,0,0,15,0,142⟩ f.hu
          (mul (mul (raise 6 f.v0) (mul (raise 25 f.v1) (raise 2 f.v3))) (mul (raise 5 f.v12) (mul t0 (raise 5 t1)))) (by decide) rfl
    · exact PairBudget.finish 22 ⟨0,0,0,0,0,110,0,759⟩ f.hu
          (mul (mul (raise 147 f.v1) (mul (raise 2 f.v8) (raise 8 f.v12))) (mul (raise 25 f.v18) (mul (raise 32 t0) (raise 4 t1)))) (by decide) rfl
    · exact PairBudget.finish 6 ⟨0,0,0,0,0,22,0,185⟩ f.hu
          (mul (mul (raise 37 f.v1) (raise 2 f.v8)) (mul (raise 3 f.v18) (mul (raise 8 t0) (raise 4 t1)))) (by decide) rfl
  · exact PairBudget.finish 1 ⟨0,0,0,0,0,5,0,39⟩ f.hu
        (mul (raise 6 f.v1) (mul f.v18 t0)) (by decide) rfl

set_option maxHeartbeats 5000000 in
lemma result {a b q α β i T L : ℕ}
    (d : Base a b q α β i T L) (_bk : AtCC.B4 b (q^β) (q^i) L)
    (hc : β ≤ α) (hr : q^(min α β) ∣ a+b+1) (_hk0 : 4*β ≤ i) (hj0 : 4*β ≤ α) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hidx := d.index
  have u18 : a*(q^β)^5 ≤ b^2*L*T*2^7 ∨
      a*(q^β)^5 ≤ a*b*T^2*2^7 ∨
      a*(q^β)^5 ≤ a^2*b*L^2*2^7 := by
    have hu := bc_01_17 d.d hr hc d.hbA d.ht d.h1
    have he : min (i) (min (β*5) (α+β)) = β*5 := by omega
    have hx := congrArg (fun t : ℕ => q^t) he
    simp only [d.d.pow_min,pow_add,pow_mul] at hx
    rw [hx] at hu
    simp only [split_max] at hu
    simpa only [or_assoc,pow_zero,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hu
  have hf := Facts.mk d.hu
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hf
  have ho := conclude (hf d.d.hab.le d.bigA d.h3 d.v12 d.size (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right d.d.pq.pos hj0) d.small u18)
  simpa only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_assoc,mul_left_comm] using ho

end stage0144

end AtBC

end RedBOneOutsideHighValuationAux
