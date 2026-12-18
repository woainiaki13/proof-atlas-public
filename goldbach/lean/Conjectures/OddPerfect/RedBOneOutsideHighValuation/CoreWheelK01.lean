import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreCoupledMix
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelBulk
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelCap61

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux PairBudget
namespace Empty.Wheel
open Outside Grid

variable {u v : Exp}

private lemma project {s : Mix} {p t : Exp} (hu : ∀ r, 0 < val u r)
    (hv : ∀ r, 0 < val v r) (d : ℕ) (h : Valid u v s) (h1 : Drops s)
    (h2 : enough p t s.p s.t d) : PairBudget.cmp u p t := by
  apply PairBudget.finish (d+1) _ hu (i:=s.p) (j:=s.t) _ (Nat.succ_pos d) h2
  apply Nat.le_of_mul_le_mul_right _ (hv s.j)
  have he := congrArg (val v) h1
  rw [val_add] at he
  exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (hv _)).trans_eq he.symm)).trans h

private structure Pay (u v : Exp) : Prop where
  hu : ∀ t, 0 < val u t
  hv : ∀ t, 0 < val v t
  we : Valid u v ⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,1,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩⟩
  ew : Valid u v ⟨⟨0,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩
  small : Valid u v ⟨⟨0,0,0,0,0,0,0,17⟩,⟨0,0,0,0,0,0,1,0⟩,⟨0,1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩
  bit : Valid u v ⟨⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩
  cap : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,4,0,0,0⟩⟩
  cost : Valid u v ⟨⟨0,0,0,0,0,0,0,1113⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,0,0,45,0⟩,⟨0,0,0,0,0,18,0,0⟩⟩
  feeU : Valid u v ⟨⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩,⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩
  feeM : Valid u v ⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩,⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩

def row12 : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨72,0,21,21,0,0,0,3177⟩,⟨0,0,0,0,21,0,171,0⟩)]

def row13 : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨3348,0,1581,1581,0,0,0,32895⟩,⟨0,0,0,0,1581,0,2394,0⟩)]

def row14 : List Packed.Row :=
  [(⟨0,2,1,1,0,0,0,0⟩,⟨2,0,0,0,1,0,0,4⟩),(⟨0,0,1,1,0,0,0,0⟩,⟨1,0,0,0,0,1,0,2⟩)]

def row15 : List Packed.Row :=
  [(⟨0,0,0,0,578,0,0,58038⟩,⟨0,0,578,578,0,0,3162,0⟩),(⟨0,0,0,0,1343,0,0,174633⟩,⟨0,0,1343,1343,0,0,9687,0⟩),(⟨0,0,0,0,629,0,0,60711⟩,⟨0,0,629,629,0,0,3333,0⟩),(⟨0,0,0,0,17,0,0,825⟩,⟨0,0,17,17,0,0,57,0⟩),(⟨2448,1224,0,0,34,0,0,78582⟩,⟨0,0,1258,1258,0,0,4218,0⟩),(⟨0,1224,595,0,629,0,0,38679⟩,⟨2448,0,0,629,0,0,2109,0⟩),(⟨0,0,0,0,1258,0,0,78582⟩,⟨0,2448,1258,34,0,0,4218,0⟩),(⟨2448,1224,0,0,0,0,0,57294⟩,⟨0,0,918,918,306,0,3078,0⟩),(⟨0,1224,646,0,578,0,0,36006⟩,⟨2448,0,0,578,0,0,1938,0⟩),(⟨0,0,0,17,1207,0,0,75909⟩,⟨0,2448,1207,0,0,0,4047,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨72,0,21,21,0,0,0,3177⟩,⟨0,0,0,0,21,0,171,0⟩)]

def row16 : List Packed.Row :=
  [(⟨0,0,0,0,578,0,0,58038⟩,⟨0,0,578,578,0,0,3162,0⟩),(⟨0,0,0,0,1343,0,0,174633⟩,⟨0,0,1343,1343,0,0,9687,0⟩),(⟨0,0,0,0,629,0,0,60711⟩,⟨0,0,629,629,0,0,3333,0⟩),(⟨0,0,0,0,17,0,0,825⟩,⟨0,0,17,17,0,0,57,0⟩),(⟨2448,1224,0,0,34,0,0,78582⟩,⟨0,0,1258,1258,0,0,4218,0⟩),(⟨0,1224,595,0,629,0,0,38679⟩,⟨2448,0,0,629,0,0,2109,0⟩),(⟨0,0,0,0,1258,0,0,78582⟩,⟨0,2448,1258,34,0,0,4218,0⟩),(⟨2448,1224,0,0,0,0,0,57294⟩,⟨0,0,918,918,306,0,3078,0⟩),(⟨0,1224,646,0,578,0,0,36006⟩,⟨2448,0,0,578,0,0,1938,0⟩),(⟨0,0,0,17,1207,0,0,75909⟩,⟨0,2448,1207,0,0,0,4047,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨3348,0,1581,1581,0,0,0,32895⟩,⟨0,0,0,0,1581,0,2394,0⟩)]

def row17 : List Packed.Row :=
  [(⟨0,0,0,0,578,0,0,58038⟩,⟨0,0,578,578,0,0,3162,0⟩),(⟨0,0,0,0,1343,0,0,174633⟩,⟨0,0,1343,1343,0,0,9687,0⟩),(⟨0,0,0,0,629,0,0,60711⟩,⟨0,0,629,629,0,0,3333,0⟩),(⟨0,0,0,0,17,0,0,825⟩,⟨0,0,17,17,0,0,57,0⟩),(⟨2448,1224,0,0,34,0,0,78582⟩,⟨0,0,1258,1258,0,0,4218,0⟩),(⟨0,1224,595,0,629,0,0,38679⟩,⟨2448,0,0,629,0,0,2109,0⟩),(⟨0,0,0,0,1258,0,0,78582⟩,⟨0,2448,1258,34,0,0,4218,0⟩),(⟨2448,1224,0,0,0,0,0,75909⟩,⟨0,0,1207,1207,17,0,4047,0⟩),(⟨0,1224,935,0,289,0,0,17391⟩,⟨2448,0,0,289,0,0,969,0⟩),(⟨0,0,0,17,1207,0,0,75909⟩,⟨0,2448,1207,0,0,0,4047,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨72,0,21,21,0,0,0,3177⟩,⟨0,0,0,0,21,0,171,0⟩)]

def row18 : List Packed.Row :=
  [(⟨0,0,0,0,578,0,0,58038⟩,⟨0,0,578,578,0,0,3162,0⟩),(⟨0,0,0,0,1343,0,0,174633⟩,⟨0,0,1343,1343,0,0,9687,0⟩),(⟨0,0,0,0,629,0,0,60711⟩,⟨0,0,629,629,0,0,3333,0⟩),(⟨0,0,0,0,17,0,0,825⟩,⟨0,0,17,17,0,0,57,0⟩),(⟨2448,1224,0,0,34,0,0,78582⟩,⟨0,0,1258,1258,0,0,4218,0⟩),(⟨0,1224,595,0,629,0,0,38679⟩,⟨2448,0,0,629,0,0,2109,0⟩),(⟨0,0,0,0,1258,0,0,78582⟩,⟨0,2448,1258,34,0,0,4218,0⟩),(⟨2448,1224,0,0,0,0,0,75909⟩,⟨0,0,1207,1207,17,0,4047,0⟩),(⟨0,1224,935,0,289,0,0,17391⟩,⟨2448,0,0,289,0,0,969,0⟩),(⟨0,0,0,17,1207,0,0,75909⟩,⟨0,2448,1207,0,0,0,4047,0⟩),(⟨0,0,0,0,81,0,0,9675⟩,⟨0,0,81,81,0,0,513,0⟩),(⟨18,0,1,1,0,0,0,1041⟩,⟨0,0,0,0,1,0,57,0⟩),(⟨3348,0,1581,1581,0,0,0,32895⟩,⟨0,0,0,0,1581,0,2394,0⟩)]

set_option maxHeartbeats 1600000 in
private lemma lifttiny (d : Pay u v)
    (tiny : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,16⟩,⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 731) (Valid.byNat d.bit 270)) (Valid.byNat d.small 2826)) (Valid.byNat d.cost 43)) (Valid.byNat tiny 774)) rfl rfl)
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 731) (Valid.byNat d.bit 270)) (Valid.byNat d.small 2826)) (Valid.byNat d.cost 43)) (Valid.byNat tiny 774)) rfl rfl)
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 24854) (Valid.byNat d.bit 9180)) (Valid.byNat d.small 43452)) (Valid.byNat d.cost 1462)) (Valid.byNat tiny 26316)) rfl rfl)
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 24854) (Valid.byNat d.bit 9180)) (Valid.byNat d.small 43452)) (Valid.byNat d.cost 1462)) (Valid.byNat tiny 26316)) rfl rfl)
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 24854) (Valid.byNat d.bit 9180)) (Valid.byNat d.small 43452)) (Valid.byNat d.cost 1462)) (Valid.byNat tiny 26316)) rfl rfl)
  · exact .inl (project d.hu d.hv 42 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 24854) (Valid.byNat d.bit 9180)) (Valid.byNat d.small 43452)) (Valid.byNat d.cost 1462)) (Valid.byNat tiny 26316)) rfl rfl)

set_option maxHeartbeats 1600000 in
private lemma liftpgsmall7 (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (small7 : Valid u v ⟨⟨0,0,0,0,0,0,0,1113⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,7,0,0,0⟩,⟨0,0,0,0,0,18,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1343) (Valid.byNat d.small 5184)) (Valid.byNat d.cost 7)) (Valid.byNat small7 72)) (Valid.byNat pg 5184)) (Valid.byNat d.cap 1422)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1343) (Valid.byNat d.small 5184)) (Valid.byNat d.cost 7)) (Valid.byNat small7 72)) (Valid.byNat pg 5184)) (Valid.byNat d.cap 1422)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1343) (Valid.byNat d.small 5184)) (Valid.byNat d.cost 7)) (Valid.byNat small7 72)) (Valid.byNat pg 5184)) (Valid.byNat d.cap 1422)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1343) (Valid.byNat d.small 5184)) (Valid.byNat d.cost 7)) (Valid.byNat small7 72)) (Valid.byNat pg 5184)) (Valid.byNat d.cap 1422)) rfl rfl))

set_option maxHeartbeats 1600000 in
private lemma liftnine (d : Pay u v)
    (nine : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,19⟩,⟨0,0,0,0,0,9,0,0⟩,⟨4,0,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 2601) (Valid.byNat d.small 2596)) (Valid.byNat d.cost 289)) (Valid.byNat nine 578)) rfl rfl)
  · exact .inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 2601) (Valid.byNat d.small 2596)) (Valid.byNat d.cost 289)) (Valid.byNat nine 578)) rfl rfl)
  · exact .inr (.inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 205479) (Valid.byNat d.small 127972)) (Valid.byNat d.cost 22831)) (Valid.byNat nine 45662)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 205479) (Valid.byNat d.small 127972)) (Valid.byNat d.cost 22831)) (Valid.byNat nine 45662)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 205479) (Valid.byNat d.small 127972)) (Valid.byNat d.cost 22831)) (Valid.byNat nine 45662)) rfl rfl))
  · exact .inr (.inl (project d.hu d.hv 152 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 205479) (Valid.byNat d.small 127972)) (Valid.byNat d.cost 22831)) (Valid.byNat nine 45662)) rfl rfl))

set_option maxHeartbeats 1600000 in
private lemma liftfa (d : Pay u v)
    (fa : Valid u v ⟨⟨1,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,4⟩,⟨0,0,0,0,0,1,0,0⟩,⟨1,0,0,0,0,0,1,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl)))
  · exact .inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat fa 18) (Valid.byNat d.ew 1)) (Valid.byNat d.cost 1)) rfl rfl))))))))))))

set_option maxHeartbeats 1600000 in
private lemma liftbothbothA (d : Pay u v)
    (both : Valid u v ⟨⟨4,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,9⟩,⟨0,0,0,0,0,3,0,0⟩,⟨4,0,0,0,0,0,1,0⟩⟩)
    (bothA : Valid u v ⟨⟨20,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,99⟩,⟨0,0,0,0,0,0,0,0⟩,⟨11,0,0,0,0,0,14,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat both 18) (Valid.byNat d.ew 21)) (Valid.byNat d.cost 3)) rfl rfl)))
  · exact .inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat both 252) (Valid.byNat d.ew 1581)) (Valid.byNat d.cost 42)) (Valid.byNat bothA 117)) rfl rfl)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat both 18) (Valid.byNat d.ew 21)) (Valid.byNat d.cost 3)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat both 252) (Valid.byNat d.ew 1581)) (Valid.byNat d.cost 42)) (Valid.byNat bothA 117)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.byNat both 18) (Valid.byNat d.ew 21)) (Valid.byNat d.cost 3)) rfl rfl))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.byNat both 252) (Valid.byNat d.ew 1581)) (Valid.byNat d.cost 42)) (Valid.byNat bothA 117)) rfl rfl))))))))))))

set_option maxHeartbeats 1600000 in
private lemma liftp2g (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (p2g : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,2,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 578) (Valid.byNat d.small 1224)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2g 1224)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 578) (Valid.byNat d.small 1224)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2g 1224)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 578) (Valid.byNat d.small 1224)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2g 1224)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 578) (Valid.byNat d.small 1224)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2g 1224)) rfl rfl)

set_option maxHeartbeats 1600000 in
private lemma liftrg (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,1⟩,⟨0,1,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 1702 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 984334) (Valid.byNat d.bit 20808)) (Valid.byNat d.small 2063664)) (Valid.byNat d.cost 5270)) (Valid.byNat high 52632)) (Valid.byNat pg 274176)) (Valid.byNat d.cap 1042236)) (Valid.byNat rg 1789488)) rfl rfl)
  · exact .inl (project d.hu d.hv 1702 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 984334) (Valid.byNat d.bit 20808)) (Valid.byNat d.small 2063664)) (Valid.byNat d.cost 5270)) (Valid.byNat high 52632)) (Valid.byNat pg 274176)) (Valid.byNat d.cap 1042236)) (Valid.byNat rg 1789488)) rfl rfl)
  · exact .inl (project d.hu d.hv 1702 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 984334) (Valid.byNat d.bit 20808)) (Valid.byNat d.small 2063664)) (Valid.byNat d.cost 5270)) (Valid.byNat high 52632)) (Valid.byNat pg 274176)) (Valid.byNat d.cap 1042236)) (Valid.byNat rg 1789488)) rfl rfl)
  · exact .inl (project d.hu d.hv 1702 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 984334) (Valid.byNat d.bit 20808)) (Valid.byNat d.small 2063664)) (Valid.byNat d.cost 5270)) (Valid.byNat high 52632)) (Valid.byNat pg 274176)) (Valid.byNat d.cap 1042236)) (Valid.byNat rg 1789488)) rfl rfl)

set_option maxHeartbeats 1600000 in
private lemma liftru (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (ru : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,1⟩,⟨0,0,1,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 629)) (Valid.byNat d.cost 1)) (Valid.byNat high 36)) (Valid.byNat d.cap 666)) (Valid.byNat ru 1224)) rfl rfl))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 629)) (Valid.byNat d.cost 1)) (Valid.byNat high 36)) (Valid.byNat d.cap 666)) (Valid.byNat ru 1224)) rfl rfl))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 629)) (Valid.byNat d.cost 1)) (Valid.byNat high 36)) (Valid.byNat d.cap 666)) (Valid.byNat ru 1224)) rfl rfl))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 629)) (Valid.byNat d.cost 1)) (Valid.byNat high 36)) (Valid.byNat d.cap 666)) (Valid.byNat ru 1224)) rfl rfl))))))

set_option maxHeartbeats 1600000 in
private lemma liftrm (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rm : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,1,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeM 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) (Valid.byNat rm 1224)) rfl rfl)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeM 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) (Valid.byNat rm 1224)) rfl rfl)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeM 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) (Valid.byNat rm 1224)) rfl rfl)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeM 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) (Valid.byNat rm 1224)) rfl rfl)))))))

set_option maxHeartbeats 1600000 in
private lemma liftrpm (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rpm : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,2,0,0,1⟩,⟨0,0,0,1,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1207) (Valid.byNat d.feeM 1224)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) (Valid.byNat rpm 1224)) rfl rfl))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1207) (Valid.byNat d.feeM 1224)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) (Valid.byNat rpm 1224)) rfl rfl))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1207) (Valid.byNat d.feeM 1224)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) (Valid.byNat rpm 1224)) rfl rfl))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 1207) (Valid.byNat d.feeM 1224)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) (Valid.byNat rpm 1224)) rfl rfl))))))))))

set_option maxHeartbeats 1600000 in
private lemma liftrt (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rt : Valid u v ⟨⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩,⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) ∧
    options u (row17) ∧
    options u (row18) := by
  simp only [row12,row13,row15,row16,row17,row18,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rt 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) rfl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rt 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) rfl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rt 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) rfl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rt 1224) (Valid.byNat d.we 1258)) (Valid.byNat d.cost 2)) (Valid.byNat high 72)) (Valid.byNat d.cap 1332)) rfl rfl)))))

set_option maxHeartbeats 1600000 in
private lemma liftrpt (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rpt : Valid u v ⟨⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩,⟨0,0,0,0,1,0,0,1⟩,⟨0,0,0,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) := by
  simp only [row12,row13,row15,row16,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rpt 1224) (Valid.byNat d.we 918)) (Valid.byNat d.cost 18)) (Valid.byNat high 36)) (Valid.byNat d.cap 972)) rfl rfl))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rpt 1224) (Valid.byNat d.we 918)) (Valid.byNat d.cost 18)) (Valid.byNat high 36)) (Valid.byNat d.cap 972)) rfl rfl))))))))

set_option maxHeartbeats 1600000 in
private lemma liftp2u (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (p2u : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,2,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩⟩) :
    options u (row12) ∧
    options u (row13) ∧
    options u (row15) ∧
    options u (row16) := by
  simp only [row12,row13,row15,row16,options]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.we 17) (Valid.byNat d.small 72)) (Valid.byNat d.cost 1)) (Valid.byNat pg 72)) (Valid.byNat d.cap 18)) rfl rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 578)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2u 1224)) rfl rfl)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 578)) (Valid.byNat d.cost 34)) (Valid.byNat d.cap 612)) (Valid.byNat p2u 1224)) rfl rfl)))))))))

set_option maxHeartbeats 1600000 in
private lemma liftrppt (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (rppt : Valid u v ⟨⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩,⟨0,0,0,0,2,0,0,1⟩,⟨0,0,0,0,0,0,0,0⟩⟩) :
    options u (row17) ∧
    options u (row18) := by
  simp only [row17,row18,options]
  refine ⟨?_ ,?_ ⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rppt 1224) (Valid.byNat d.we 1207)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) rfl rfl))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat rppt 1224) (Valid.byNat d.we 1207)) (Valid.byNat d.cost 35)) (Valid.byNat high 36)) (Valid.byNat d.cap 1278)) rfl rfl))))))))

set_option maxHeartbeats 1600000 in
private lemma liftpu (d : Pay u v)
    (pg : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩⟩)
    (high : Valid u v ⟨⟨0,0,0,0,0,0,0,1096⟩,⟨0,0,0,0,0,0,57,0⟩,⟨17,0,0,0,74,0,0,0⟩,⟨0,0,0,0,0,18,0,34⟩⟩)
    (pu : Valid u v ⟨⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩⟩) :
    options u (row17) ∧
    options u (row18) := by
  simp only [row17,row18,options]
  refine ⟨?_ ,?_ ⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 289)) (Valid.byNat d.cost 17)) (Valid.byNat d.cap 306)) (Valid.byNat pu 1224)) rfl rfl)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (project d.hu d.hv 0 (Valid.plus (Valid.plus (Valid.plus (Valid.plus (Valid.byNat d.feeU 1224) (Valid.byNat d.we 289)) (Valid.byNat d.cost 17)) (Valid.byNat d.cap 306)) (Valid.byNat pu 1224)) rfl rfl)))))))))

variable {a b α β i T L s G j c e : ℕ}

lemma parts (u : Budget a b 61 s α β i L G j) (hf : b ∣ row a)
    (ds : 61^i+L=a^2*b*T) :
    ∃ U M : ℕ, 0<U ∧ 0<M ∧ 0<T ∧ weight 61 s+j=U*M*T ∧
      b*61^α*U ≤ a^2*2 ∧ 61^β*M ≤ b^2*2 := by
  have hba := (((Nat.coprime_primes u.h.pb u.h.pq).mpr
    (u.h.hqa.trans u.h.hab).ne').pow_right α).mul_dvd_of_dvd_of_dvd hf u.h.hA
  obtain ⟨U,hU⟩ := hba
  obtain ⟨M,hM⟩ := u.h.hB
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hU;unfold row at hU;omega)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hM;unfold row at hM;omega)
  have ht : 0 < T := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at ds;exact (Nat.add_pos_left (pow_pos (by decide : 0 < (61:ℕ)) i) L).ne' ds)
  have ha := u.h.ha
  have hab := u.h.hab
  refine ⟨U,M,hu,hm,ht,?_,?_,?_⟩
  · have hh := u.he
    rw [hU,hM,ds] at hh
    have ha0 := u.h.pa.pos
    have hb0 := u.h.pb.pos
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a^2*b^2*(61^α*61^β) by positivity)
    rw [mul_assoc (weight 61 s+j) (a^2) (b^2),mul_assoc _ (a^2*b^2) (61^α*61^β)] at hh
    rw [hh]
    ring
  · rw [← hU,mul_comm (a^2)]; exact (row_bound (by omega : 3 ≤ a)).le
  rw [← hM,mul_comm (b^2)]; exact (row_bound (by omega : 3 ≤ b)).le

structure Paid (u : Exp) : Prop where
  p12 : options u row12
  p13 : options u row13
  p14 : options u row14
  p15 : options u row15
  p16 : options u row16
  p17 : options u row17
  p18 : options u row18

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5400000 in
lemma payment (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hf : b ∣ row a) (ds : 61^i+L=a^2*b*T) (hT : a^2*b*T ≤ 2*61^i)
    (h60 : 2^60 ≤ 61^3*G) :
    Paid (Grid.params a b 61 α β i (61^3*G) L) := by
  obtain ⟨U,M,hu,hm,ht,hW,hU,hM⟩ := parts u hf ds
  obtain ⟨p,F,h,hp,hF,hh,hcap,hcost,hs⟩ := packing61 d u (.inl hf) hu hm ht hW
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hl : 0<L := by have := u.h.hl;omega
  have hg := u.hg
  have hw : 0 < weight 61 s := by unfold weight tailQ;positivity
  let P := Grid.params a b 61 α β i (61^3*G) L
  let Q := fun r : ℕ => (⟨weight 61 s,G,U,M,p,F,h,r⟩ : Exp)
  have hd (r : ℕ) (hr : 0<r) : Pay P (Q r) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t
      simp only [val,P,Grid.params]
      positivity
    · intro t
      simp only [val,Q]
      positivity
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.hI.le
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.hI.ge
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_right G (show (2:ℕ)^17 ≤ 61^3 by decide)
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h60
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hcap
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hcost
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hU
    · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hM
  have hp14 : options P row14 := by
    simp only [row14,options]
    rcases gap u hf with h1|h1
    · left
      have ht := Nat.mul_le_mul_right (61^α*61^β) h1
      simp only [PairBudget.cmp,val,P,Grid.params,pow_zero,pow_one,mul_one,one_mul,u.hI]
      simpa only [mul_comm,mul_assoc,mul_left_comm] using ht
    right
    rw [u.hI] at h1
    apply Nat.le_of_mul_le_mul_left _ hw
    simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h1
  suffices options P row12 ∧ options P row13 ∧ options P row15 ∧ options P row16 ∧
      options P row17 ∧ options P row18 by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := this
    exact ⟨h1,h2,hp14,h3,h4,h5,h6⟩
  have d1 := hd 1 (by decide)
  rcases hs with hs|hn|hf'|⟨h1,h2⟩
  · rcases hs with hs|⟨hpg,hs|⟨r,hr,hp',hr'⟩⟩
    · apply lifttiny d1
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hs
    · apply liftpgsmall7 d1
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hs
    have hd' := hd r hr
    have h7 : 2^1096*(weight 61 s)^17*p^74 ≤ F^18*(61^3*G)^57*r^34 := by
      apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ)<2^17 by positivity)
      rw [mul_pow 2 (r^2) 17,← pow_mul r 2 17,show (2:ℕ)*17=34 by decide] at hp'
      rw [show (1113:ℕ)=1096+17 by decide,pow_add] at hp'
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hp'
    have htp {m} (ht' : m ≤ T) := (Nat.mul_le_mul_left (a^2*b) ht').trans hT
    rcases hr' with h0|h0|h0|h0|h0|h0|⟨h1,h2⟩
    · apply liftp2g hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    · apply liftrg hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    · apply liftru hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    · apply liftrm hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    · apply liftrpm hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    · apply liftrt hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using htp h0
    have first : options P row12 ∧ options P row13 ∧ options P row15 ∧ options P row16 := by
      rcases h1 with h0|h0
      · apply liftrpt hd'
        · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
        · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
        simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using htp h0
      · apply liftp2u hd'
        · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
        · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
        simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
    obtain ⟨h12,h13,h15,h16⟩ := first
    refine ⟨h12,h13,h15,h16,?_⟩
    rcases h2 with h0|h0
    · apply liftrppt hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using htp h0
    · apply liftpu hd'
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hpg
      · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h7
      simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h0
  · apply liftnine d1
    simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hn
  · apply liftfa d1
    simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,show (2:ℕ)^4=16 by decide,mul_comm,mul_left_comm,mul_assoc] using hf'
  apply liftbothbothA d1
  · simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h1
  simpa only [Valid,PairBudget.cmp,val,P,Q,Grid.params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h2

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Interpolation PairBudget
namespace Empty.Grid

variable {a b c q e s α β i T L G H j : ℕ}

structure Frame (a b q α β i T L H : ℕ) : Prop where
  ctx : Context a b q α β i T L 2 1 true 1
  hl : α ≤ β
  st : Wheel.Start a b q α β i T L
  paid : Wheel.Paid (params a b q α β i H L)
  bound : 2^60 ≤ H
  tight : (q^β)^50 ≤ b^77
  large : 2^3 ≤ L
  bad : ¬ (q^α)^7*(q^β)^7 ≤ H^7*a^2*b^2*(q^i)^2*L^5

namespace Frame
variable (u : Frame a b q α β i T L H)
include u

lemma hu : ∀ p, 0 < val (params a b q α β i H L) p := by
  have ha := u.ctx.h.pa.pos
  have hb := u.ctx.h.pb.pos
  have hq := u.ctx.h.pq.pos
  have hl : 0<L := by have := u.ctx.h.hl;omega
  have hh : 0<H := lt_of_lt_of_le (by positivity) u.bound
  intro p
  simp only [val,params]
  positivity

lemma sameUp (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    a^2*b*q^α ≤ 2*q^i := by
  rw [min_eq_left u.hl] at hr
  have h : q^α ≤ T := (u.st.same hr).elim id (fun h => h.trans ht)
  exact (Nat.mul_le_mul_left _ h).trans u.st.Thi

lemma sameDown (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) : q^α ≤ L := by
  rw [min_eq_left u.hl] at hr
  exact (u.st.same hr).elim (fun h => h.trans ht) id

lemma crossUp (ht : L ≤ T) (hr : q^(min α β) ∣ a+b+1) :
    a^4*b^2*q^α ≤ 2^4*(q^i)^2 := by
  rw [min_eq_left u.hl] at hr
  have h : q^α ≤ 2^2*T^2 := (u.st.cross hr).elim id
    (fun h => h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)))
  calc
    _ ≤ a^4*b^2*(2^2*T^2) := Nat.mul_le_mul_left _ h
    _ = 2^2*(a^2*b*T)^2 := by ring
    _ ≤ 2^2*(2*q^i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u.st.Thi _)
    _ = _ := by ring

lemma crossDown (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) : q^α ≤ 2^2*L^2 := by
  rw [min_eq_left u.hl] at hr
  exact (u.st.cross hr).elim
    (fun h => h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))) id

lemma up (ht : L ≤ T) : a^2*b*L ≤ 2*q^i :=
  (Nat.mul_le_mul_left _ ht).trans u.st.Thi

lemma down (ht : T ≤ L) : q^i ≤ a^2*b*L :=
  u.st.Tlo.trans (Nat.mul_le_mul_left _ ht)

end Frame

lemma make61 (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hf : b ∣ row a) (hl : α ≤ β) (hi : i ≤ 2*β) (ds : Setup a b 61 α β i T L 2 1) :
    Frame a b 61 α β i T L (61^3*G) := by
  have h3 : 3 ∣ 61-1 := by decide
  have h60 := u.large60 d h3
  have st := Wheel.Start.make u.h hf hl hi ds
  have hb3 : b % 3=1 := by
    have heq : sig (a^2) = row a := by
      rw [sig_pp u.h.pa]
      simp [Finset.sum_range_succ,row]
      ring
    have hb := u.h.hab
    have ha := u.h.ha
    have hx := (prime_index u.h.pa u.h.pb (by decide)
      (heq.symm ▸ hf : b ∣ sig (a^2))).resolve_left (by omega)
    omega
  have pay := Wheel.payment d u hf (by simpa only [pow_one] using ds.he) st.Thi h60
  exact ⟨⟨u.h,ds,h3,by simpa using hf,fun _ => hb3⟩,hl,st,pay,h60,
    Pad61.tight b β (u.h.hqa.trans u.h.hab) u.h.hB,
    (by have := u.h.hLq;omega),u.limit⟩

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Interpolation PairBudget
namespace Empty.Grid

variable {a b c e s α β i T L G j : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma budget13 (d : Data a b c 13 e s) (u : Budget a b 13 s α β i L G j)
    (hf : b ∣ row a) :
    PairBudget.cmp (params a b 13 α β i (13^3*G) L)
      ⟨0,0,0,0,23,0,0,680⟩ ⟨0,0,23,23,0,0,77,0⟩ := by
  have h := Wheel.cost13 d u (.inl hf)
  have e : (weight 13 s)^23 * 2^680 ≤ (13^3*G)^77 := by
    apply (Nat.mul_le_mul_right _ h).trans
    rw [mul_pow,←pow_mul,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  simp only [PairBudget.cmp,val,params,pow_zero,mul_one,one_mul,u.hI,mul_pow]
  have hv := Nat.mul_le_mul_left ((13^α)^23*(13^β)^23) e
  simp only [mul_pow] at hv ⊢
  convert hv using 1 <;> ring

lemma payGap {q} (u : Budget a b q s α β i L G j) (hf : b ∣ row a) :
    options (params a b q α β i (q^3*G) L) Wheel.row14 := by
  have hw : 0 < weight q s := by have := u.h.pq.pos;unfold weight tailQ;positivity
  simp only [Wheel.row14,options]
  rcases Wheel.gap u hf with h1|h1
  · left
    have ht := Nat.mul_le_mul_right (q^α*q^β) h1
    simp only [PairBudget.cmp,val,params,pow_zero,pow_one,mul_one,one_mul,u.hI]
    simpa only [mul_comm,mul_assoc,mul_left_comm] using ht
  right
  rw [u.hI] at h1
  apply Nat.le_of_mul_le_mul_left _ hw
  simpa only [PairBudget.cmp,val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma make13 (d : Data a b c 13 e s) (u : Budget a b 13 s α β i L G j)
    (hf : b ∣ row a) (hl : α ≤ β) (hi : i ≤ 2*β) (ds : Setup a b 13 α β i T L 2 1) :
    Frame a b 13 α β i T L (13^3*G) := by
  have h3 : 3 ∣ 13-1 := by decide
  have h60 := u.large60 d h3
  have st := Wheel.Start.make u.h hf hl hi ds
  have hb3 : b % 3=1 := by
    have heq : sig (a^2) = row a := by
      rw [sig_pp u.h.pa]
      simp [Finset.sum_range_succ,row]
      ring
    have hb := u.h.hab
    have ha := u.h.ha
    have hx := (prime_index u.h.pa u.h.pb (by decide)
      (heq.symm ▸ hf : b ∣ sig (a^2))).resolve_left (by omega)
    omega
  let P := params a b 13 α β i (13^3*G) L
  have hg := u.hg
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hl' : 0 < L := by have := u.h.hl;omega
  have hu : ∀ r, 0 < val P r := by
    intro r
    simp only [P,val,params]
    positivity
  have hs : PairBudget.cmp P ⟨0,0,0,0,0,0,0,60⟩ ⟨0,0,0,0,0,0,1,0⟩ := by
    simpa only [P,PairBudget.cmp,val,params,pow_zero,pow_one,mul_one,one_mul] using h60
  have hv := budget13 d u hf
  have h1 : PairBudget.cmp P ⟨0,0,0,0,17,0,0,2319⟩ ⟨0,0,17,17,0,0,129,0⟩ :=
    e2 hu 1379 41777 hs 1020 hv rfl
  have h2 : PairBudget.cmp P ⟨0,0,0,0,578,0,0,58038⟩ ⟨0,0,578,578,0,0,3162,0⟩ :=
    e2 hu 689 470917 hs 17340 hv rfl
  have pay : Wheel.Paid P := ⟨.inl h1,.inl h1,payGap u hf,.inl h2,.inl h2,.inl h2,.inl h2⟩
  exact ⟨⟨u.h,ds,h3,by simpa using hf,fun _ => hb3⟩,hl,st,pay,h60,
    Wheel.tight (.inl rfl) (u.h.hqa.trans u.h.hab) u.h.ob u.h.hB,
    (by have := u.h.hLq;omega),u.limit⟩

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Interpolation PairBudget
namespace Empty.Grid

variable {a b c q e s α β i T L G H j : ℕ}

structure Later (a b q α β i T L H : ℕ) : Prop where
  ctx : Context a b q α β i T L 2 1 true 1
  hl : α ≤ β
  st : Wheel.StartCore a b q α β i T L
  bound : 2^60 ≤ H
  tight : (q^β)^50 ≤ b^77
  bad : ¬ (q^α)^7*(q^β)^7 ≤ H^7*a^2*b^2*(q^i)^2*L^5

namespace Later
variable (u : Later a b q α β i T L H)
include u

lemma hu : ∀ p, 0 < val (params a b q α β i H L) p := by
  have ha := u.ctx.h.pa.pos
  have hb := u.ctx.h.pb.pos
  have hq := u.ctx.h.pq.pos
  have hl : 0<L := by have := u.ctx.h.hl;omega
  have hh : 0<H := lt_of_lt_of_le (by positivity) u.bound
  intro p
  simp only [val,params]
  positivity

lemma sameUp (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    a^2*b*q^α ≤ 2*q^i := by
  rw [min_eq_left u.hl] at hr
  have h : q^α ≤ T := (u.st.same hr).elim id (fun h => h.trans ht)
  exact (Nat.mul_le_mul_left _ h).trans u.st.Thi

lemma sameDown (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) : q^α ≤ L := by
  rw [min_eq_left u.hl] at hr
  exact (u.st.same hr).elim (fun h => h.trans ht) id

lemma crossUp (ht : L ≤ T) (hr : q^(min α β) ∣ a+b+1) :
    a^4*b^2*q^α ≤ 2^4*(q^i)^2 := by
  rw [min_eq_left u.hl] at hr
  have h : q^α ≤ 2^2*T^2 := (u.st.cross hr).elim id
    (fun h => h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)))
  calc
    _ ≤ a^4*b^2*(2^2*T^2) := Nat.mul_le_mul_left _ h
    _ = 2^2*(a^2*b*T)^2 := by ring
    _ ≤ 2^2*(2*q^i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u.st.Thi _)
    _ = _ := by ring

lemma crossDown (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) : q^α ≤ 2^2*L^2 := by
  rw [min_eq_left u.hl] at hr
  exact (u.st.cross hr).elim
    (fun h => h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))) id

lemma up (ht : L ≤ T) : a^2*b*L ≤ 2*q^i :=
  (Nat.mul_le_mul_left _ ht).trans u.st.Thi

lemma down (ht : T ≤ L) : q^i ≤ a^2*b*L :=
  u.st.Tlo.trans (Nat.mul_le_mul_left _ ht)

end Later

lemma later (d : Data a b c q e s) (u : Budget a b q s α β i L G j)
    (hf : b ∣ row a) (hl : α ≤ β) (ds : Setup a b q α β i T L 2 1)
    (hq : q=13 ∨ q=61) (h3 : 3 ∣ q-1) :
    Later a b q α β i T L (q^3*G) := by
  have h60 := u.large60 d h3
  have st := Wheel.StartCore.make u.h hf hl ds
  have hb3 : b % 3=1 := by
    have heq : sig (a^2) = row a := by
      rw [sig_pp u.h.pa]
      simp [Finset.sum_range_succ,row]
      ring
    have hb := u.h.hab
    have ha := u.h.ha
    have hx := (prime_index u.h.pa u.h.pb (by decide)
      (heq.symm ▸ hf : b ∣ sig (a^2))).resolve_left (by omega)
    omega
  exact ⟨⟨u.h,ds,h3,by simpa using hf,fun _ => hb3⟩,hl,st,h60,
    Wheel.tight hq (u.h.hqa.trans u.h.hab) u.h.ob u.h.hB,u.limit⟩

def first13 : Packed.Row :=
  (⟨0,0,0,0,23,0,0,680⟩,⟨0,0,23,23,0,0,77,0⟩)

def first61 : Packed.Row :=
  (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)

def norm61 : List Packed.Row :=
  [(⟨0,0,0,0,43,0,0,11253⟩,⟨0,0,43,43,0,0,627,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩)]

structure Premium (P : Exp) : Prop extends Wheel.Paid P where
  pcost : PairBudget.cmp P first61.1 first61.2
  norm : options P norm61

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
lemma premium (d : Data a b c 61 e s) (u : Budget a b 61 s α β i L G j)
    (hf : b ∣ row a) (hl : α ≤ β) (ds : Setup a b 61 α β i T L 2 1) :
    Premium (params a b 61 α β i (61^3*G) L) := by
  have hz := u.large60 d (by decide)
  have st := Wheel.StartCore.make u.h hf hl ds
  refine ⟨Wheel.payment d u hf (by simpa only [pow_one] using ds.he) st.Thi hz,?_,?_⟩
  · have hp := Wheel.power61 d u (.inl hf) hz
    simp only [PairBudget.cmp,val,params,first61,pow_zero,mul_one,one_mul,u.hI]
    have hv := Nat.mul_le_mul_left ((61^α)^13*(61^β)^13) hp
    simp only [mul_pow] at hv ⊢
    convert hv using 1 <;> ring
  simp only [options,norm61,PairBudget.cmp,val,params,pow_zero,mul_one,one_mul,u.hI]
  rcases Wheel.norm61 d u (.inl hf) hz with h|h
  · left
    have hv := Nat.mul_le_mul_left ((61^α)^43*(61^β)^43) h
    simp only [mul_pow] at hv ⊢
    convert hv using 1 <;> ring
  right
  have hv := Nat.mul_le_mul_left ((61^α)^59*(61^β)^59) h
  simp only [mul_pow] at hv ⊢
  convert hv using 1 <;> ring

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid
open PairBudget Interpolation Packed
namespace Extension

variable {a b X R I L Z D Y : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_gate (hi : I=Y*X*R)
    (h : D^2319*Y^17 ≤ Z^129) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,17,0,0,2319⟩ ⟨0,0,17,17,0,0,129,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^17*R^17) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_pu (hi : I=Y*X*R)
    (h : D^1432*Y^17*(b*X)^36 ≤ a^72*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,36,36,0,17,0,0,1432⟩ ⟨72,0,17,17,0,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^17*R^17) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_pm (hi : I=Y*X*R)
    (h : D^1489*Y^17*R^36 ≤ b^72*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,36,17,0,0,1489⟩ ⟨0,72,17,17,0,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^17*R^17) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_l1 (hi : I=Y*X*R)
    (h : D^4246*Y^68 ≤ I^17*Z^228*L^67) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,68,0,0,4246⟩ ⟨0,0,68,68,17,67,228,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^68*R^68) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_l2 (hi : I=Y*X*R)
    (h : D^2172*Y^34 ≤ I^6*Z^114*L^36) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,34,0,0,2172⟩ ⟨0,0,34,34,6,36,114,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^34*R^34) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_l3 (hi : I=Y*X*R)
    (h : D^14718*Y^187 ≤ I^54*Z^627) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,187,0,0,14718⟩ ⟨0,0,187,187,54,0,627,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^187*R^187) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_l5 (hi : I=Y*X*R)
    (h : D^4434*Y^68 ≤ I^18*Z^228) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,68,0,0,4434⟩ ⟨0,0,68,68,18,0,228,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^68*R^68) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_l4 (hi : I=Y*X*R)
    (h : D^19364*Y^306 ≤ I^82*Z^1026*L^296) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,306,0,0,19364⟩ ⟨0,0,306,306,82,296,1026,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^306*R^306) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_h1 (hi : I=Y*X*R)
    (h : D^4629*a^216 ≤ Y^59*Z^285) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨216,0,59,59,0,0,0,4629⟩ ⟨0,0,0,0,59,0,285,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^59*R^59) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_h2 (hi : I=Y*X*R)
    (h : D^8481*I^198 ≤ Y^317*Z^627*L^198) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,317,317,198,0,0,8481⟩ ⟨0,0,0,0,317,198,627,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^317*R^317) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_single (hi : I=Y*X*R)
    (h : D^1432*Y^17*(b*X)^72 ≤ a^144*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,72,72,0,17,0,0,1432⟩ ⟨144,0,17,17,0,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^17*R^17) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_over (hi : I=Y*X*R)
    (h : D^11139*I^243 ≤ Y^355*Z^741*L^324) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,355,355,243,0,0,11139⟩ ⟨0,0,0,0,355,324,741,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^355*R^355) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_tx1 (hi : I=Y*X*R)
    (h : D^2658*Y^16 ≤ Z^114) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,16,0,0,2658⟩ ⟨0,0,16,16,0,0,114,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^16*R^16) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_tx2 (hi : I=Y*X*R)
    (h : D^1242*a^24 ≤ Y^7*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨24,0,7,7,0,0,0,1242⟩ ⟨0,0,0,0,7,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^7*R^7) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_link1 (hi : I=Y*X*R)
    (h : D^3177*Y^15 ≤ Z^171*L^36) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,15,0,0,3177⟩ ⟨0,0,15,15,0,36,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^15*R^15) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

lemma move_link2 (_hi : I=Y*X*R)
    (h : I*R^5 ≤ D^12*b^10*L) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,5,1,0,0,0⟩ ⟨0,10,0,0,0,1,0,12⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,pow_one,mul_one,one_mul]
  convert h using 1 <;> ring

lemma move_link3 (_hi : I=Y*X*R)
    (h : a*R^1 ≤ D*b^2) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,pow_one,mul_one,one_mul]
  convert h using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_turn1 (hi : I=Y*X*R)
    (h : D^2208*Y^16 ≤ Z^114) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,16,0,0,2208⟩ ⟨0,0,16,16,0,0,114,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^16*R^16) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_turn2 (hi : I=Y*X*R)
    (h : D^1047*a^24 ≤ Y^7*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨24,0,7,7,0,0,0,1047⟩ ⟨0,0,0,0,7,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^7*R^7) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_s1 (hi : I=Y*X*R)
    (h : D^17175*Y^73 ≤ Z^969) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,73,0,0,17175⟩ ⟨0,0,73,73,0,0,969,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^73*R^73) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_s2 (hi : I=Y*X*R)
    (h : D^2925*a^36 ≤ Y^3*Z^171) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨36,0,3,3,0,0,0,2925⟩ ⟨0,0,0,0,3,0,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^3*R^3) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_s3 (hi : I=Y*X*R)
    (h : D^915*a^54 ≤ Y^19*Z^57) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨54,0,19,19,0,0,0,915⟩ ⟨0,0,0,0,19,0,57,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^19*R^19) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_s4 (hi : I=Y*X*R)
    (h : D^4413*a^216 ≤ Y^59*Z^285) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨216,0,59,59,0,0,0,4413⟩ ⟨0,0,0,0,59,0,285,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^59*R^59) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mu0 (hi : I=Y*X*R)
    (h : D^3213*Y^51*(b*X)^72 ≤ a^144*Z^171) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,72,72,0,51,0,0,3213⟩ ⟨144,0,51,51,0,0,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^51*R^51) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mu1 (hi : I=Y*X*R)
    (h : D^3736*Y^51 ≤ I^16*Z^171) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,51,0,0,3736⟩ ⟨0,0,51,51,16,0,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^51*R^51) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mu2 (hi : I=Y*X*R)
    (h : D^2069*Y^34*(b*X)^65 ≤ Z^114*a^130*L^42) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,65,65,0,34,0,0,2069⟩ ⟨130,0,34,34,0,42,114,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^34*R^34) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mu3 (hi : I=Y*X*R)
    (h : D^6498*I^168*Y^136*(b*X)^1170 ≤ Z^456*a^2340*L^336) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,1170,1170,0,304,0,0,6498⟩ ⟨2340,0,136,136,0,336,456,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^136*R^136) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mm0 (hi : I=Y*X*R)
    (h : D^3213*Y^51*R^72 ≤ b^144*Z^171) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,72,51,0,0,3213⟩ ⟨0,144,51,51,0,0,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^51*R^51) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mm1 (hi : I=Y*X*R)
    (h : D^3736*Y^51 ≤ I^16*Z^171) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,0,51,0,0,3736⟩ ⟨0,0,51,51,16,0,171,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^51*R^51) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mm2 (hi : I=Y*X*R)
    (h : D^2069*Y^34*R^65 ≤ Z^114*b^130*L^42) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,65,34,0,0,2069⟩ ⟨0,130,34,34,0,42,114,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^34*R^34) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
lemma move_mm3 (hi : I=Y*X*R)
    (h : D^6498*I^168*Y^136*R^1170 ≤ Z^456*b^2340*L^336) :
    PairBudget.cmp ⟨a,b,X,R,I,L,Z,D⟩ ⟨0,0,0,1170,304,0,0,6498⟩ ⟨0,2340,136,136,0,336,456,0⟩ := by
  simp only [PairBudget.cmp,val,pow_zero,mul_one,one_mul]
  have hv := Nat.mul_le_mul_left (X^136*R^136) h
  simp only [hi,mul_pow] at hv ⊢
  convert hv using 1 <;> ring

def row_sq : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,36,36,0,17,0,0,1432⟩,⟨72,0,17,17,0,0,57,0⟩),
   (⟨0,0,0,36,17,0,0,1489⟩,⟨0,72,17,17,0,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩),
   (⟨0,0,317,317,198,0,0,8481⟩,⟨0,0,0,0,317,198,627,0⟩)]

def row_turn : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,0,0,0,16,0,0,2208⟩,⟨0,0,16,16,0,0,114,0⟩),
   (⟨24,0,7,7,0,0,0,1047⟩,⟨0,0,0,0,7,0,57,0⟩)]

def row_gu : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,36,36,0,17,0,0,1432⟩,⟨72,0,17,17,0,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩),
   (⟨0,0,317,317,198,0,0,8481⟩,⟨0,0,0,0,317,198,627,0⟩),
   (⟨0,0,0,72,51,0,0,3213⟩,⟨0,144,51,51,0,0,171,0⟩),
   (⟨0,0,0,0,51,0,0,3736⟩,⟨0,0,51,51,16,0,171,0⟩),
   (⟨0,0,0,65,34,0,0,2069⟩,⟨0,130,34,34,0,42,114,0⟩),
   (⟨0,0,0,1170,304,0,0,6498⟩,⟨0,2340,136,136,0,336,456,0⟩)]

def row_gm : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,0,0,36,17,0,0,1489⟩,⟨0,72,17,17,0,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩),
   (⟨0,0,317,317,198,0,0,8481⟩,⟨0,0,0,0,317,198,627,0⟩),
   (⟨0,72,72,0,51,0,0,3213⟩,⟨144,0,51,51,0,0,171,0⟩),
   (⟨0,0,0,0,51,0,0,3736⟩,⟨0,0,51,51,16,0,171,0⟩),
   (⟨0,65,65,0,34,0,0,2069⟩,⟨130,0,34,34,0,42,114,0⟩),
   (⟨0,1170,1170,0,304,0,0,6498⟩,⟨2340,0,136,136,0,336,456,0⟩)]

def row_strong : List Packed.Row :=
  [(⟨0,0,0,0,73,0,0,17175⟩,⟨0,0,73,73,0,0,969,0⟩),
   (⟨36,0,3,3,0,0,0,2925⟩,⟨0,0,0,0,3,0,171,0⟩),
   (⟨54,0,19,19,0,0,0,915⟩,⟨0,0,0,0,19,0,57,0⟩),
   (⟨216,0,59,59,0,0,0,4413⟩,⟨0,0,0,0,59,0,285,0⟩)]

def row_sq3 : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,72,72,0,17,0,0,1432⟩,⟨144,0,17,17,0,0,57,0⟩),
   (⟨0,0,0,36,17,0,0,1489⟩,⟨0,72,17,17,0,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨0,0,355,355,243,0,0,11139⟩,⟨0,0,0,0,355,324,741,0⟩)]

def row_gum : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,72,72,0,17,0,0,1432⟩,⟨144,0,17,17,0,0,57,0⟩),
   (⟨0,0,0,72,51,0,0,3213⟩,⟨0,144,51,51,0,0,171,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩),
   (⟨0,0,317,317,198,0,0,8481⟩,⟨0,0,0,0,317,198,627,0⟩)]

def row_tur : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,0,0,0,16,0,0,2658⟩,⟨0,0,16,16,0,0,114,0⟩),
   (⟨24,0,7,7,0,0,0,1242⟩,⟨0,0,0,0,7,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨0,0,355,355,243,0,0,11139⟩,⟨0,0,0,0,355,324,741,0⟩)]

def row_guLink : List Packed.Row :=
  [(⟨0,0,0,0,17,0,0,2319⟩,⟨0,0,17,17,0,0,129,0⟩),
   (⟨0,36,36,0,17,0,0,1432⟩,⟨72,0,17,17,0,0,57,0⟩),
   (⟨0,0,0,0,68,0,0,4246⟩,⟨0,0,68,68,17,67,228,0⟩),
   (⟨0,0,0,0,34,0,0,2172⟩,⟨0,0,34,34,6,36,114,0⟩),
   (⟨0,0,0,0,187,0,0,14718⟩,⟨0,0,187,187,54,0,627,0⟩),
   (⟨0,0,0,0,68,0,0,4434⟩,⟨0,0,68,68,18,0,228,0⟩),
   (⟨0,0,0,0,306,0,0,19364⟩,⟨0,0,306,306,82,296,1026,0⟩),
   (⟨216,0,59,59,0,0,0,4629⟩,⟨0,0,0,0,59,0,285,0⟩),
   (⟨0,0,317,317,198,0,0,8481⟩,⟨0,0,0,0,317,198,627,0⟩),
   (⟨0,0,0,72,51,0,0,3213⟩,⟨0,144,51,51,0,0,171,0⟩),
   (⟨0,0,0,0,51,0,0,3736⟩,⟨0,0,51,51,16,0,171,0⟩),
   (⟨0,0,0,65,34,0,0,2069⟩,⟨0,130,34,34,0,42,114,0⟩),
   (⟨0,0,0,0,15,0,0,3177⟩,⟨0,0,15,15,0,36,171,0⟩),
   (⟨0,0,0,5,1,0,0,0⟩,⟨0,10,0,0,0,1,0,12⟩),
   (⟨1,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩)]

end Extension

structure Extra (P : Exp) : Prop where
  sq : options P Extension.row_sq
  turn : options P Extension.row_turn
  gu : options P Extension.row_gu
  gm : options P Extension.row_gm
  strong : options P Extension.row_strong
  sq3 : options P Extension.row_sq3
  gum : options P Extension.row_gum
  tur : options P Extension.row_tur
  guLink : options P Extension.row_guLink

end RedBOneOutsideHighValuationAux.Empty.Grid

namespace RedBOneOutsideHighValuationAux.Empty.Grid.WheelK01
open PairBudget Interpolation Packed

def g35 := onWheel (Rect.idx [193,2115,4096]) (Rect.idx [6656,6218,6531,6406,2498]) 3 5 34

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply35 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g35.list := by
  exact moveWheel u.ctx (Rect.idx [193,2115,4096]) (Rect.idx [6656,6218,6531,6406,2498])
    3 5 34 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [2349302612288,3964474591552,3855784071488,325617746176,452781441281,634939146498,3155710183680,5186968750337,7005541665026,3343278264576,8880386920705,0xbd293d65102,1686881605888,5789503887617,8587229436162,959719833921,7431256082753,7615703011649,118575857856,237151715521,355727573186,237151715523,118575857860,398462109888,1196759894209,1937201055938,1880718035139,0xee8cc048c4,1438708748480,4503690531009,9018564497602,0x9eb772a50c3,9542731845828,1672192432320,5893273884865,0xa30d68698c2,0xc66ce0d18c3,0x9f9da5398c4,997274714496,4453454514560,3229438693760,501221333376,309321400579,4312093362435,0x9eef3415103,8091881871619,54994012288,164982032513,329964062850,384958072963,329964062852,164982032517,54994012294,514540032128,1964071866497,4375514697858,6205248491651,6191917813892,4254765142149,1937410510982,0xff32df1880,4199693457537,9380731459714,0xc24840c1883,0xc2a56029884,9246139226245,4249688316038,834317648194,0x9d49cbb0942,0x9aed378d142,1196313385280,3888383465793,4098497648962,284122466501,5278758097093,6120708643013,572863824257,7453682076033,176432484416,705729925185,1764324806722,2822919688259,3352217129028,2822919688261,1764324806726,705729925191,176432484424,5076084347265,471842986048,1901120428097,4891999672386,8161276139587,0x96ea0f19844,9707922954309,7191347140678,3922070673479,1712595572808,1693580433793,182157705476,2444661164292,5201192800516,3675257739524,2792914749888,501209354375,1501301658048,1121067571335,114933701056,289847673155,4621698664771,5867799826755,100244527104,501222610945,1503667820546,3007335634947,4511003449348,5112470575109,4511003449350,3007335634951,1503667820552,501222610953,100244527114,2902184270147,57856624838,1951692640454,2017706907846,539119174018,5571390900610,3136009294210,488051939401,770687441282,626088249605,0xfc0bb85105,877532190981,910204813761,3056993438145,26919194760,1405117878721,69861513352,397452614081,121438470468,1516478105924,1448553992516,210114189636,495447443968,250900238535,297823359488,463594199239,18725263872,151798104451,1252085270915,129321079171,118575863882,389860809091,163826370822,183586558214,314001873158,414757372352,414757372354,1374574315970])
      (Rect.idx [193,2176,2115,4096]) (Rect.idx [193,2115,4096]) (Rect.idx [6656,6218,6531,6406,2498])
      3 5 34 10 10 (by decide +kernel))

def g22 := onWheel (Rect.idx [194,2176,2114,4096]) (Rect.idx [387,4545,4357,2372]) 2 4 17

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply22 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g22.list := by
  exact moveWheel u.ctx (Rect.idx [194,2176,2114,4096]) (Rect.idx [387,4545,4357,2372])
    2 4 17 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [590211,1867968,27427011,163991747,19976384,16699648,46319873,29116672,20662592,7786816,196137092,143446146,17617024,198299779,135188674,26935554,18678017,13779200,53299329,86919298,22726784,53496066,11403585,39831744,116803778,79972545,10535232,30099777,14172544,65556550,8933440,120803395,109531205,79646786,136859716,29294786,20152513,3557760,126734469,25249988,26149123,13977733,2380160,139710660,5032195,14090562,91967747,18499906,24989767,3065990,9160774,9160768,64014403,27445317,54872130,27445313,54872132,91148546,63721601,66474177,51138817,33443905,9142468,17715521,3067912,30494722,48779267,3067904,12210177,57921540,48779269,30494726,12210183,27349314,3426689,8470913,54284422,11602117,6095108,2773377,5130688,70996165,7080196,233920,57528580,7883075,3948930,6115400,14471491,4917634,10342535,3049670,5132674,9652673,22237382,9734405,3047748,3150273,47597700,75122819,68438211,13369667,17518853,3361092])
      (Rect.idx [194,2176,2114,4096]) (Rect.idx [194,2176,2114,4096]) (Rect.idx [387,4545,4357,2372])
      2 4 17 8 8 (by decide +kernel))

def g24 := onWheel (Rect.idx [128,2048]) (Rect.idx [4228,4416]) 2 3 22

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply24 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g24.list := by
  exact moveWheel u.ctx (Rect.idx [128,2048]) (Rect.idx [4228,4416])
    2 3 22 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [208212100,2914926784,1700368576,2706706562,1596264576,2325006592,520523844,1665667137,2394394690,936939584,1249251395,2290305216,2498498689,69419264,1665667265,1110446211,5135812738,2567915648,4025370753,1041043712,555237570,485834945,277628996,555239489,832849986,277628992,555239491,3192539330,694026497,2567915651,3331344577,1700368578,2637318401,34718016,277614598,277614592,1943277571,832835589,1665667074,832835585,1665667076,832848002,832848000,832848001,832835841,694044992,208228421,1110460548,381718848])
      (Rect.idx [128,2048]) (Rect.idx [128,2048]) (Rect.idx [4228,4416])
      2 3 22 6 7 (by decide +kernel))

def g44 := onWheel (Rect.idx [129,2055]) (Rect.idx [4547,4298,4485,4236,4672,4423,4174,514]) 2 7 53

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply44 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g44.list := by
  exact moveWheel u.ctx (Rect.idx [129,2055]) (Rect.idx [4547,4298,4485,4236,4672,4423,4174,514])
    2 7 53 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0x4f57aeafa66c1c0,0x10e733d79bce89c0,0xa1c5f46c099c180,0x241e4d6133c0c181,0x333fb53a8f84c182,0x1cb69bc80acb8980,0x350188da75b80981,0x40d99ce8991a0982,0x81c20fe6e49d180,0x64654fc10919181,0x1535a352ad291182,0x175b5ff7a7bc140,0xc7575a8a9154141,0x15873ee3f5a34142,0x1b7fd121c3b8c143,0xe64500c29924144,0x1dea312f90270940,0x48b5cdde5f908941,0x74fefc9281fc8942,0x57788fff4b368943,0x202f4c6d95eb8944,0x62bd453d7305140,0x58cf6c4ee2f1141,0x1e68118435689142,0x520fd96ce72a1143,0x61ee627c5fcd9144,0x376474461cd8100,0xa7d7852d0cd8101,0x14f637fc39838102,0x187db07376870103,0x14c3fa2785a90104,0xa2726a5a15f0105,0x30a0bbaef118106,0x12524c13d6130900,0x36d53a2cbcaa0901,0x7269737539440902,0x8e1813b1c9a80903,0x8a46190ebe830904,0x5851880c87580905,0x2f3144e6a6600906,0x214ab3943ffd100,0x5e2d564a4169101,0x2147490467f11102,0x5656b151d38e9103,0x80ae891b96b01104,0x842c7ae1a2489105,0x5a9284f82a599106,0xdd728c66bcc41c1,0x5e70b0df17c0c0,0x1807e890062c0c1,0x3c49a3942f8c0c2,0x60f71af099340c3,0x72ac3c1a6d9c0c4,0x5fb3e5e7d85c0c5,0x39c33982addc0c6,94958369932263623,0x360a0fc6fcc0c8,0x11de611fbf6a89c1,0x391b9f6e6ba88c0,0xe0f98f7014488c1,0x226c600c122488c2,0x3553ea6640f708c3,0x3c4f4ec81bee88c4,0x2e86440e5b7788c5,0x188adcdf205d88c6,0x5a35284f18b08c7,96847032495163592,0x636018153650c0,0x2c854c09e8e10c1,0xf837b5fa3d410c2,0x2d5bf0fad7fc10c3,0x52883e444ace10c4,0x6d074cbb62b210c5,0x6883c54f06cc10c6,0x4aab4fb3d2a410c7,0x257f026a5fd210c8,0x31ac9299d2504183,7581227432411264,0x86ab6e505a0081,0x194024af10e0082,0x3280495e21c0083,0x4bc06e0d32a0084,0x55da16533960085,0x4bc06e0d32a0086,0x3280495e21c0087,0x194024af10e0088,0x86ab6e505a0089,7581227432411274,0x1fa6c31bf0888983,0x38e4c393114880,76280022948399233,0x2e2ef57d9b2c882,0x4f521c4b6d9c883,0x5a93012c316c884,0x371877f971d4885,0xf7a65b31578886,0x5170ef647dd8887,0x687a6dec4988888,0x5339159e4e30889,0x2cd74f6baf4888a,0x3054a54351d09183,0x69d4c22c721080,0x220434e5d8e1081,0x670fe5fc3ce9082,0xd037e9a09b69083,0x138d78f7d72d9084,0x1618eba673111085,0x13266d9b7fa89086,0xc4441b7f3ed9087,0x5823d10d8689088,94425343661510793,8101473256657034,0x524bbd25382c145,0x1a151b2ec564c945,0x35de2c20240840,90974729188935745,0x46b399ea2f40842,0xa85649e47080843,0x12f01b834ca80844,0x1a8359b7d1b80845,0x1dab5e4db3d40846,0x1a8359b7d1b80847,0x12f01b834ca80848,0xa85649e47080849,0x46b399ea2f4084a,90974729188935755,0x35de2c2024084c,0x57884c3ed4bc1145,0xf6813e4011040,0x632c3cdc0a9041,0x18d9b1e60469042,0x459bc3bd5179043,0x97e479517139044,0x10869c1d8e781045,0x17a2cf5d9ead1046,0x1bdcbda6d20b9047,0x1b461d25b2f59048,0x15f26f65d4da1049,0xe6a47678cdf104a,0x77d368e18c9904b,0x2fad2b821f4904c,0x436f078f10c107,0x464efa85c2d8a00,0xe805170caee0907,0x464efa85c2dd200,0x28432c907f221107,0xd778b08091000,0x5e44cd383f1001,0x1791334e0fc1002,0x40cf4d16ab51003,0x8782e700da91004,0xdfe3676595a1005,0x12c7b4e2348d1006,0x14ac846f55d11007,0x12c7b4e2348d1008,0xdfe3676595a1009,0x8782e700da9100a,0x40cf4d16ab5100b,0x1791334e0fc100c,0x5e44cd383f100d,0xd778b0809100e,0x76323249530c1c2,5685920574308553,0xbb9bd00c79b89c2,0x1d5eefec3dfc8c9,0x821ac14a6ed51c0,0x326ece8673d91c1,0x326ece8673d91c2,0xc8d74539cc610c9,0x17aaa47f5f294184,0x75bd609859c0984,0xf9238c14a6888b,0x21f22f48d2f59184,0x36f158223dd08b,0x2498c6af50e8146,0x1a78dfcb1ec5c946,0x2a0c58a9fa2a9146,0xd0bceafc8b904d,0x8cd85c1dbcc201,8825982026563848,0x5a304aeef94a01,0x4e0a92a857f0908,0x1bfb4769ba19201,0x960c72aafaf1108,0x47cbe33153841c3,0x6bbc5840480ca,0x36dc2603891c9c3,0x67a8068a8ec8ca,0xb4898fd0e2a91c3,0x20de7ccaa5810ca,0x8893ca603654185,0x47c3e049dc64985,0x2f22669c1f888c,0x1302e0f2365e1185,0xe02925383d08c,0x2dcafe89818147,0x20447316a418a40,0xdfb38e838e44947,0x1b4e5ae8b755240,0xe750481bc281147,9476534290518094,0x1776ed54c850200,0x1776ed54c850202])
      (Rect.idx [129,2112,2055,4096]) (Rect.idx [129,2055]) (Rect.idx [4547,4298,4485,4236,4672,4423,4174,514])
      2 7 53 14 10 (by decide +kernel))

def g27 := onWheel (Rect.idx [195,2112]) (Rect.idx [4357,4544,4482,324]) 2 4 12

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply27 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g27.list := by
  exact moveWheel u.ctx (Rect.idx [195,2112]) (Rect.idx [4357,4544,4482,324])
    2 4 12 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [200965,985283,3641602,395520,215424,1296643,5017794,1380674,1773765,213252,803072,297217,1378436,2558082,690304,2164867,395397,889024,2756801,2363649,6197380,2363521,5017730,6590595,1589506,1575041,5509315,1196353,411906,3838085,102408,987138,1576963,102400,397313,1871876,1576965,987142,397319,411969,803075,4034756,100486,201088,608578,3019011,674177,805124,2164930,1837249,704832,1589505,84164,868674,1577094,495936,692352,2101318,331840,4067395,3543109,2756674,1183809,4526148,823552,397697,886976,1184065,409923,790599,411845,1478916,411971,116934,901315,1392834,1097921,508096,297030,297024,2066499,886853,1771586,886849,1771588,311492,200776,37312,495939,397510,412034,313605,299143,397698,115012])
      (Rect.idx [195,2112,4096]) (Rect.idx [195,2112]) (Rect.idx [4357,4544,4482,324])
      2 4 12 8 7 (by decide +kernel))

def g19 := onWheel (Rect.idx [192,2112]) (Rect.idx [4100,2178,256]) 2 0 6

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply19 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g19.list := by
  exact moveWheel u.ctx (Rect.idx [192,2112]) (Rect.idx [4100,2178,256])
    2 0 6 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [86020,409664,409728,212992,215106,215042,213184,84098,82176])
      (Rect.idx [192,2112,4096]) (Rect.idx [192,2112]) (Rect.idx [4100,2178,256])
      2 0 6 4 6 (by decide +kernel))

def g26 := onWheel (Rect.idx [194,2113]) (Rect.idx [4481,4293]) 2 3 10

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply26 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g26.list := by
  exact moveWheel u.ctx (Rect.idx [194,2113]) (Rect.idx [4481,4293])
    2 3 10 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [102785,692417,233664,987266,200832,594049,559297,428224,297216,495684,299073,561218,102464,626755,987267,493698,297088,460929,114944,200960,493762,36870,36864,233475,102405,200706,102401,200708,198787,114945,889026,297217,115008,594177,594052,102720,82178,757955,528642,35137,299329,233541,133315,82241,51396,114881,114882,100420,198721,297026,100416,198723,69702,51584,34948,299204,37248,49474,364803,102722,84353,102597,100672,200837])
      (Rect.idx [194,2176,2113,4096]) (Rect.idx [194,2113]) (Rect.idx [4481,4293])
      2 3 10 6 7 (by decide +kernel))

def g41 := onWheel (Rect.idx [64]) (Rect.idx [2052,2240,130]) 1 2 5

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply41 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g41.list := by
  exact moveWheel u.ctx (Rect.idx [64]) (Rect.idx [2052,2240,130])
    1 2 5 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [98432,84096,84032,84033,84034,51200,83969,116738,83971,51204,65665,84097,65728,51392,32898])
      (Rect.idx [64,2048]) (Rect.idx [64]) (Rect.idx [2052,2240,130])
      1 2 5 4 4 (by decide +kernel))

def g25 := onWheel (Rect.idx [196,2178,4096]) (Rect.idx [4357,4482]) 2 3 12

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply25 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g25.list := by
  exact moveWheel u.ctx (Rect.idx [196,2178,4096]) (Rect.idx [4357,4482])
    2 3 12 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [135429,723136,592000,721089,461056,2820227,1708226,1249538,2361539,854275,528706,659653,264452,721090,360640,295168,2232451,2820226,1443908,1706050,1837123,2035907,1968321,1509634,1446084,1640577,1184003,528518,36936,1380419,786562,393344,655489,1478724,331782,528387,528389,626692,2754754,393473,1118277,1902724,327875,135175,393347,327938,593990,723077,98500,98372,196673,294978,98368,196675,198726,1181892,200775,1247489,233664,200832,102464,200960,526657,131331,37248,133254,131204,33028,36872,1642626,921666,331778,2035844,198976,919617,329792,1314949,594180,330050,395461,135303,133443,67782,67590,67584,460803,198661,395266,198657,395268,657477,102598,36864,135553,790657,397377,135169,921793,397633,790785,332099,135554,67845,102720])
      (Rect.idx [196,2178,4096]) (Rect.idx [196,2178,4096]) (Rect.idx [4357,4482])
      2 3 12 8 6 (by decide +kernel))

def g21 := onWheel (Rect.idx [128,71,2048]) (Rect.idx [2180,4416,4165]) 2 3 18

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply21 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g21.list := by
  exact moveWheel u.ctx (Rect.idx [128,71,2048]) (Rect.idx [2180,4416,4165])
    2 3 18 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [99174532,246466752,287850688,73646210,73744512,73678977,503269506,269600896,335857857,8929536,404113537,24135748,48252993,72370242,24135744,48252995,233687171,49725634,330680514,156143810,256821505,49472,44437572,149721153,214437954,85004352,109154371,154374336,223252610,145002624,223252609,147263681,231196928,78254211,94703872,63504641,45957313,73535745,25333766,25333760,177311747,75993093,151982082,75993089,151982084,70601024,34705728,32900,98435,51206,51200,247811,116741,215042,116737,215044,20303941])
      (Rect.idx [128,71,2048]) (Rect.idx [128,71,2048]) (Rect.idx [2180,4416,4165])
      2 3 18 8 7 (by decide +kernel))

def g37 := onWheel (Rect.idx [256,201,2176,4096]) (Rect.idx [6784,6471,578,6659,2438]) 3 6 56

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply37 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g37.list := by
  exact moveWheel u.ctx (Rect.idx [256,201,2176,4096]) (Rect.idx [6784,6471,578,6659,2438])
    3 6 56 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0xc0a783ad5e880180,0x12dc14853432c0980,0x33467511daee1180,0x6a223aa006f20140,0x7edcd07fa4980141,0x8f273c37ed6c0142,0x1213105ec72d60940,0x1f6f1a33c38160941,0x327d5bbea32170942,0x2df492fc51ae9140,0xd0c7ee6b89659141,0x1da5663bd30291142,0x3898618bc6f80181,0x1e8ecdf530645940,0x64bd580b571f5941,0xb1b2d44137db5942,0x1ce9a8e5246be8981,0xddc86c055a451181,0xc37d0ca369f0100,0x186fa1946d3e0101,0x24a7725ea3dd0102,0x186fa1946d3e0103,0xc37d0ca369f0104,0x720158ac9a5781c0,0x5583d45d5fdf5981,0x778286f1862b8900,0x111c4409f3a230901,0x1c96918b70c908902,0x191f3c6eb64770903,0x114fac8a745398904,0xb47632cc748c09c0,0x1355e623e8d71100,0x6123d1d7e5491101,0x123716a8d1d9e1102,0x1d8dbfd37bf1c1103,0x22291628710491104,0x32d5171402f191c0,0x25050197e67a0143,0x17c370a7bca35900,0x53c8d7d2950b5901,0xae94c5b5d5f9d902,0xde86dbc0bbead903,0xb69e1196e5155904,0x13efcc32da6459c0,0x239fbafe691f30943,0x2544d96ecc3399143,0x6e7de01686820182,0xbe59177d12bd5943,0x82535dc246a08c0,0x186fa1946d3e08c1,0x30df4328da7c08c2,0x39047904fee608c3,0x30df4328da7c08c4,0x186fa1946d3e08c5,0x82535dc246a08c6,0x280ffd12ea0888982,0x6f7fcd7944290c0,0x1d448824da2e90c1,0x47f79e3614d110c2,0x72294884876290c3,0x82c3d235d9ae10c4,0x6a91465f428c90c5,0x3e799b877ec590c6,0x12c3a2e7b75881182,0xdb453d47b5258c0,0x357d0b934b2c58c1,0x7d934f2ab28a58c2,0xbd188298c13458c3,0xceec759beb8858c4,0xa063b069689258c5,0x59e0100c250e58c6,0x2e910b32ed45c1c1,0x1c832e6bf6acd980,0x7fb7d14cb198d982,0x5d3b8d8ee9100905,0xdbd8abc62db909c1,0x183476dd3e9b01105,0xb1a0addad8bc91c1,0x104a6bb848d40144,0x512839fc3d32d905,0x41b5eebb51a60200,0x379edcc09f6359c1,0x1761a3e5a47070944,0x2844c6b0fb45080,0xa06a3ac07b85081,0x18fb7d2da51c5082,0x27c61eae66205083,0x2ef405eda5645084,0x2727ccab2bb85085,0x181dd72920245086,0x95335a85f205087,0x2254e691fdc5088,0x46f9404d8a898a00,0x225b09f901b4c9144,0x5249df37d3dd880,0x15b5dc4f1b3b5881,0x3a8fdef2dfd35882,0x67fc51f0dbea5883,0x8db74f568750d884,0x912c6b83d0775885,0x76a2ee8d953f5886,0x49367b8f99285887,0x237b7e29edc1d888,0x1d6f173f318b1200,0xee9418a260a0183,0x82604ff4a1d05944,0x997cdc1ec575a00,0xf15c6bfc9dbb0983,0x17928688e68e10c7,0x15345df85b2f61183,0x2081c4c5ac9e58c7,0x29714f1cece081c2,0x7b5d7fde75b7d983,0x1d291168ef720906,0xa4b1bd5646b509c2,0xc3c1d2ca36401106,85897804849895488,0x5f5d9fdf5505841,0x11e18df9dff05842,0x23c31bf3bfe05843,0x35a4a9ed9fd05844,0x3ccbaf84c6305845,0x35a4a9ed9fd05846,0x23c31bf3bfe05847,0x11e18df9dff05848,0x5f5d9fdf5505849,85897804849895498,0xa7be01f108a211c2,0x5e43fe4ea9e1906,0x37868281ac524201,0x3cf9bdc86f0d59c2,0x453625ac4d060945,8912644027715721,0x22219313d4b90a01,0x128f5e9bd6f831145,0xb73ea2eafa55889,0x4c0334f33c581201,0x9c8a05f951b0184,0x3f7ee381113e5945,0x251d18b941aa0240,0x16ea5a36b7645a01,0x9d7d36c7b6c00984,0x511fc4e430d10c8,495146890450944,0xa8e0037185801,0x24f100c0d45802,0x57f4ac75c85803,0x9e52033a685804,0xdda60484f85805,0xf809050eb45806,0xdda60484f85807,0x9e52033a685808,0x57f4ac75c85809,0x24f100c0d4580a,0xa8e003718580b,495146890450956,0x6c4f82447d60a40,0xc29dcc4d59021184,0x6f44660c83658c8,0xea0ebe704551240,0x336f03f81441c3,0x4ebcafce95a85984,8912644027730183,0x311f514c9765a40,0x59e5e025cc009c3,0x2c3e81c6e8a11107,0x7201f5da37e191c3,0x1a00dce5ec309907,0x257f5c934b00202,0x3683ff6f30e959c3,0x11df2bc37a540946,0x547001b8c108a,0x27b403482bef8a02,0x810a23918ac41146,0x294216b6258588a,0x26343633c0221202,0xa8e0037180185,0x1449d25005f85946,0xee52340051f4241,0x112d5e440d48da02,0x13e8be2e0aa10985,0x10ae5f1a85804a41,0x282dd75003911185,0x3e5f7b81be58c9,0x17b78b8889921241,0x2afa51be0ed01c4,0x1828dcfdbacbd985,0x547001b8c4908,0xc5fd5e189230280,0x65220a0479b5a41,0x1b520cbb21d809c4,0x93addc4d6e51108,0x282e473223d0a80,0x597ec571310d1c4,0xf56f32e853c9908,0x2b4609887bd1280,0x318f42ae3e74203,0x7a9ec1fa9b819c4,0x66d136d1e1da80,0xb230f67ef14ca03,0xcd3bf7efafa1147,0x102bbc5ed8db5203,495146890428806,0xa140fc2502a5947,678309985731138,0x12788db5be0cda03,0x5911470c2120986])
      (Rect.idx [256,201,2176,4096]) (Rect.idx [256,201,2176,4096]) (Rect.idx [6784,6471,578,6659,2438])
      3 6 56 12 13 (by decide +kernel))

def g34 := onWheel (Rect.idx [192,2114,4096]) (Rect.idx [6343,6656,6218,6531,4358]) 3 5 27

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply34 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g34.list := by
  exact moveWheel u.ctx (Rect.idx [192,2114,4096]) (Rect.idx [6343,6656,6218,6531,4358])
    3 5 27 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [17289314624,10716531008,638161216,27004475712,8292532480,8784445697,9467461890,2498021632,10440853761,3642657026,18389340416,8150323457,778981634,29520697600,80495253761,126628534530,4600529217,6571247937,34444661057,437059776,874119361,1311178946,874119363,437059780,5802100928,10131409089,14670104770,7604603075,3484682436,15900774592,26248941761,41387462850,23802548419,17322840260,23110981824,72462833857,142686689474,169866664131,144564885700,21909307776,5706369408,8949715328,16682391936,1174929667,7905413379,32262902019,116141070595,191105152,573311105,1146620034,1337723011,1146620036,573311109,191105158,7928877184,22208843905,42721349762,45679775875,35817459844,13490065541,2484211846,11815524480,40898402433,93088684162,132939815043,144096270468,109037918341,63211313286,9967829314,25623923010,55971565890,64995662145,72797559106,1054034117,1262424261,77519100101,629932417,4167403905,646451264,2585792577,6464475202,10343157827,12282499140,10343157829,6464475206,2585792583,646451272,38484758913,3862960192,15499597889,39257708610,64033265731,78531139652,69707962437,47698090054,22922532935,8424659016,31564437889,683016452,16467560708,19872207108,65166514436,4324295104,12061608384,1933463687,12084728256,22971979911,6783080896,1090584899,5391878467,42644459843,373364736,1866799105,5600385026,11200763907,16801142788,19041294341,16801142790,11200763911,5600385032,1866799113,373364746,47234521411,209389766,2946568390,27228149958,2045378946,15385823618,19300929922,1796020297,17599175042,2384070917,10942927109,19033233669,2420654529,12262115777,118575240,22971929025,5840050312,9899219393,455344452,5923408196,1427493188,7801903428,1441432064,2420640256,921915591,1615974912,3178076359,1346738688,569196931,2701003139,5128835459,437065802,893114755,619317510,2151682310])
      (Rect.idx [192,2176,2114,4096]) (Rect.idx [192,2114,4096]) (Rect.idx [6343,6656,6218,6531,4358])
      3 5 27 10 11 (by decide +kernel))

def g43 := onWheel (Rect.idx [64]) (Rect.idx [4102,4289,4227]) 2 3 7

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply43 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g43.list := by
  exact moveWheel u.ctx (Rect.idx [64]) (Rect.idx [4102,4289,4227])
    2 3 7 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [51392,37056,32896,32897,32898,51328,116865,116866,69760,135297,135298,34880,67649,100418,67651,34884,69696,135233,200770,135235,69700,36864,102401,200706,233475,200708,102405,36870,49345,37057,84099,69763])
      (Rect.idx [64,2048]) (Rect.idx [64]) (Rect.idx [4102,4289,4227])
      2 3 7 6 5 (by decide +kernel))

def g42 := onWheel (Rect.idx [128,2052]) (Rect.idx [4232,4419,4170,4357,4544]) 2 5 31

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply42 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g42.list := by
  exact moveWheel u.ctx (Rect.idx [128,2052]) (Rect.idx [4232,4419,4170,4357,4544])
    2 5 31 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [171127767360,335975500096,12321095936,149719744769,95308284162,400563718400,649180563713,520674429186,50959728832,92891594945,139487101122,84163182787,46894956740,323669084352,716290214081,1225732606146,0xfd482148c3,812036999364,109790466240,27717079233,157119631554,561537241283,582227153092,24473518208,73420521601,146841026690,171314528387,146841026692,73420521605,24473518214,76469946496,237282347137,526720583810,715374872707,779627579524,586628614277,365787760774,13816303744,90142560385,367624147074,860077379715,1172727943300,1138333012101,715443687558,494263599425,632148937025,10665283905,54765963328,219063797825,547659466818,876255135811,0xf245ca4844,876255135813,547659466822,219063797831,54765963336,12605411392,56539959361,185483513922,402694361155,686957285444,877232738373,888113516614,670902669383,386639745096,80077717763,178204313859,15146242048,75731128321,227193344002,454386667523,681579991044,772457320453,681579991046,454386667527,227193344008,75731128329,15146242058,299450565,302594607301,397390467269,73721397632,28679555456,102400921984,140722653319,298834284679,378328940866,550675630402,183228862784,26195431746,145942728777,57320947972,426821159172,170390524160,44267884801,258926268674,814365692163,599707308292,4663656646,116821280966,102763319494,47995095425,52793790849,44283381896,55747629192,183874224451,193772538179,157033451843,34956103754,2909487365,298315024645,385048924421,36860707264,39260033472])
      (Rect.idx [128,2112,2052,4096]) (Rect.idx [128,2052]) (Rect.idx [4232,4419,4170,4357,4544])
      2 5 31 10 9 (by decide +kernel))

def g40 := onWheel (Rect.idx [128,69,2048]) (Rect.idx [4352]) 2 2 15

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply40 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g40.list := by
  exact moveWheel u.ctx (Rect.idx [128,69,2048]) (Rect.idx [4352])
    2 2 15 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [104415360,1198208,118912,37111872,37963841,37963842,1855552,15749185,15749186,1065089,35801217,15749249,64897216,10782912,987328,526336,1050625,1574914,1050627,526340,1101824,2183169,3264514,2183171,1101828,870467,13914179,540802,68438146,15831170,852161,25118913,13586625,33341696,16845056,1741056])
      (Rect.idx [128,69,2048]) (Rect.idx [128,69,2048]) (Rect.idx [4352])
      2 2 15 6 6 (by decide +kernel))

def g33 := onWheel (Rect.idx [192,134,2112,2056]) (Rect.idx [4359,4672,4234,326,4547]) 2 6 52

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply33 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g33.list := by
  exact moveWheel u.ctx (Rect.idx [192,134,2112,2056]) (Rect.idx [4359,4672,4234,326,4547])
    2 6 52 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0x2bb456fc5f6a0180,0x4414a66ef6e4980,0x1d98084d9fd25180,0x3cb9cac4abb4140,0x2a2b69eb7e74141,0x351edbcfd2d4142,0x112386c55588c940,0x1280daa5bf614941,0x22be58e36fee4942,0x1d26a11f71275140,0x3bb481f09497d141,0x5a3b2faa5242d142,0x22944161a5790181,0x10cef12b3bb60981,0x844cb4b556c100,0xbf2f85fbec4101,74397220323082498,0x4abc8fd71c4103,9003925853716740,0x2d2db78573a95181,0x121ac50ab7b54900,0x23a8270180374901,0x34382469bbb34902,0x2025c0d521724903,0xd2e236865974904,0x10931736bbbc5100,0x29ea0561b3295101,0x54d3a61cf3b15102,0x604d40e577c4d103,0x5a3f2dc584765104,0x2838e926dbfc81c0,0xe125831d15e89c0,0x73c5afe6288143,0x182a075cba3ad1c0,0x1551c2b74d924943,6750846358208704,0x469f8ecfa1c0c1,0x8a6680d799c0c2,0x9b5d1e49ae40c3,0x7d7f75d6ffc0c4,0x355b4f256a40c5,0xae43dea44c0c6,0x3e6d680dc7da5143,0x2b65e90026c8c0,0x3b48e5bc9448c1,0x394d91f63048c2,0x5cbdcd537908c3,0xb21eb854c888c4,0xe3c302507508c5,0x6f78f0460b08c6,0x7335d3905ffd0c0,0x14dde3f27f64d0c1,0x29309dbbed3cd0c2,0x2e9172ea3d8950c3,0x2734fea7281850c4,0x1288244429c150c5,0x624fb6c5482d0c6,0x85f83467b170182,0x354f7ca913b10982,0x273d97012d0105,0x37c2519bcaa3d182,0x3ceb0e73c380905,640894263754880,0x91b8f4bb80081,6408942637547650,0x246e3d2ee00083,0x2b42e8a7aa0084,0x246e3d2ee00085,6408942637547654,0x91b8f4bb80087,640894263754888,0x310bb584fef1d105,0x2379ba709e9c01c1,0x26b5332359c880,0x96d8bddc45c881,0x1701a94d9154882,0x23755e03ab34883,0x2815602e68cc884,0x1ef0b1ed1aec885,74771776160090246,0x42693d63a14887,0x796e548388888,0x34db3af9e4e089c1,0x9eb148cbdd5080,0x29ea1ddce3b5081,0x6dd4052466bd082,0xbbd3616444c5083,0xf11b9af5c9e5084,0xe427f63d16d5085,0xa6f632eabf2d086,0x58f6d6aae125087,0x23ae9d195c05088,0xc5885ba5624144,0x17a4f543404ad1c1,0x13f46ed6e3b9c944,0x5e1cc8b9180c7,0x1fdf873ca469d144,0x22d7577799a4200,0x29fb02012908c7,0xd2d010167398a00,0x29170a0f7190c7,0xf5b17d33ffc183,0xb11bf6f24965200,0xc24bf0fa0840,0x3cb7bb4e20841,0xb62731ea60842,6408942637549635,9613413956323396,0x26b52101ce0845,9613413956323398,6408942637549639,0xb62731ea60848,0x3cb7bb4e20849,0xc24bf0fa084a,0x2fe31390763f0983,7304347459506240,0x812e9aa5765041,0x182685e06eb5042,0x301f81f462cd043,0x47eaf43bdc4d044,0x511d904ec9d5045,0x472bb17aa635046,0x2f0e4729833d047,0x1742d4e209bd048,0x79367d43355049,6503229629812810,5076467264438534,0x1b410409e79ed183,0x1d7125d59ac0906,0x14ff0385bf225106,0xe67d182780281c2,4539667701598345,0x8f9e94bcc7409c2,0x8f5ef9f17d5089,6281773534953797,0xab311907d03d1c2,0x3b6f099332cc945,0xc24bf0fa5000,0x48dc7a5dc5001,0xff03ac4825002,0x25f2d510d45003,0x444eb2b7e45004,0x5fa1609b0c5005,0x6b03d3b9b25006,0x5fa1609b0c5007,0x444eb2b7e45008,0x25f2d510d45009,0xff03ac482500a,0x48dc7a5dc500b,0xc24bf0fa500c,427262842503368,97066548228706629,0xc104e9e3a38201,0x9a49bc0e7c8c8,0x241c5e7cdf078a01,0x31098f810dd0c8,0xdfca4021274184,0x3bd057136175201,0xc548643c2838984,0x91b8f4bb904b,534078553145607,0xbab54d213c7d184,78455359014781504,0x6cd6e766530907,0x55b5d1d9298a40,0x1b6287abb03d107,0x2fc2ca079d801c3,0x40aea04caced240,854525685008522,0x5a65fb11c1809c3,7565257747583114,4617940124483910,0x19c7d20f4c3491c3])
      (Rect.idx [192,134,2112,2056,4096]) (Rect.idx [192,134,2112,2056]) (Rect.idx [4359,4672,4234,326,4547])
      2 6 52 12 11 (by decide +kernel))

def g39 := onWheel (Rect.idx [259,2176,4096]) (Rect.idx [6720,6595,6282,2562,6470]) 3 5 26

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply39 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g39.list := by
  exact moveWheel u.ctx (Rect.idx [259,2176,4096]) (Rect.idx [6720,6595,6282,2562,6470])
    3 5 26 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [3323969856,3912714560,7452528960,774045952,2167210241,4446880002,2662926592,7064652033,16445311234,8738902272,19323359489,32726651138,2361016641,7526435137,10646851905,2289402048,4578803905,6868205762,4578803907,2289402052,6224283840,16416901313,33493944514,38122424515,34814232772,1592082816,7484936384,21414678721,45789057218,58606588099,61603254468,5485349248,3395096960,3672834307,3030784384,18471684355,31442604291,3458435200,10375301249,20750600322,24209033347,20750600324,10375301253,3458435206,282263874,3632599168,12618895489,31583113346,49627467907,61588639876,53593968773,36541239430,4197665090,1748113536,6602758273,17143371906,28710148227,38387095684,38435920005,32347396230,15413711170,4143782208,10564409665,16527726914,17737189573,1914651009,43710648517,10694871425,290263425,2279670020,6602758529,1165791296,4663152705,11657875522,18652598339,22149959748,18652598341,11657875526,4663152711,1165791304,17119250692,112935360,635115584,2641107009,7533107266,14285805635,21471238212,24544024645,22769440838,16016742471,8831309896,26263163140,3039119808,4219279616,12545235201,24524560642,28883818755,25029712132,1037046208,1117126979,1597118912,15593771143,572197187,20718917767,9064321347,14407768387,6884427974,1066484098,132061184,660281345,1980831746,3961657347,5942482948,6734813189,5942482950,3961657351,1980831752,660281353,132061194,26476941510,3990800770,3181779136,10564409537,24405416130,35159480515,39769348292,31462463685,19784145094,1734152578,7284857218,7738591493,925548993,3218085961,13687984389,5110122945,13868865797,2281591233,1136591172,2641107393,4624224392,4658563396,11288778888,7097389380,185125376,9492175172,143413760,163463555,559618560,9550532807,2252163459,7791646919,346050947,3996785027,3049294086,493633986,779360330,6233133318,3110554050,5290334470,382046658,1613437378,1776355653,4062419081,1703022917,678742529,3528857925,1560826369,251134340,660281857,3068760264,394398084,2257524936,2380272004,1052318084,61706816,185123267,106895936,828117255,1617381827,818485511,1061589443,51730883,759892294,1159305354,970101062,812632578,1505040710])
      (Rect.idx [259,2176,4096]) (Rect.idx [259,2176,4096]) (Rect.idx [6720,6595,6282,2562,6470])
      3 5 26 10 10 (by decide +kernel))

def g31 := onWheel (Rect.idx [259,2176,4097]) (Rect.idx [451,4484,4672]) 2 4 14

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply31 {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g31.list := by
  exact moveWheel u.ctx (Rect.idx [259,2176,4097]) (Rect.idx [451,4484,4672])
    2 4 14 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [98560,4245760,1491136,2080961,3260610,3754176,7424193,12208322,196865,6048001,901248,1785985,2670722,1785987,901252,1868096,1886336,4540545,8767618,9259139,8177796,3361088,1786051,2838848,10045635,1786114,608320,1787969,3557442,4147267,3557444,1787973,608326,7194882,479296,1593409,3756098,5591107,6508612,5328965,3428422,2949441,2937088,7491841,11817218,3950725,2705729,1196228,1868160,6312257,7358660,1296768,118784,413697,1003522,1593347,1888260,1593349,1003526,413703,118792,999683,2248896,6312129,11915458,13455555,11325636,2052480,3557635,1396807,1016130,10965251,1591430,3164482,1265792,3952769,8474754,11096195,11227268,7688325,4214918,2359681,7786818,2574533,919937,999684,6115525,983488,3953025,2541828,215488,413768,393539,6705412,1069504,215363,1396871,1114498,5460291,1001670,493954,2347206,983489,3363202,805125,1313217,409924,2380037,1593793,330052,199168,413832,393603,2576708,381440,413895,524738,1528195,411910,199106,315654,709058,198981,723457,115076,905541,414209,592259,297348,197059,102788,86592])
      (Rect.idx [259,2176,4160,4097]) (Rect.idx [259,2176,4097]) (Rect.idx [451,4484,4672])
      2 4 14 8 9 (by decide +kernel))

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.fork 6 5
(.fork 7 0
(.fork 8 2
(.fork 9 2
(.fork 3 3
(.fork 1 0
(.fork 10 1
(.fork 0 3
(.done 13 [831522,0,307202,0] [0xfcc10211f2c2ea60324680514dfa212c2e1a9cae02b13340a42,0,0x30c208c8b1a244386c53b2c0c23414fe02d8ac19a2,0,0xd08348240453100d880b1107a100942] [0x848423240989c2132514a72025d004ceca1ce,0x1a10f8056422022a3c26800b441c9,0x1080080bb7021c0e442253c65575f153cfd89a4fdc0d27ee0d2,0xa62a6c07e1408263a5091e19bc11c023228f1dba10a785d8389fc80cca560e056])
(.fork 0 9
(.fork 14 6
(.fork 4 14
(.fork 5 7
(.done 11 [] [] [0x8044820d20e3969211b161ed2608d,0x2ec0205d8d9f0b49e838e6a360cfd0dc1c959750a78c2c814051ac116,0x8044e80d3a63989011d7a1f12208d,0x2910045f260d4e6c3987f21260901f3588091,0x30103b42025e0c1b51483c8e8e543d0aa08e,0x359f0023a0204a0021527bc73f251877f9bb09a71ae094,0x3012634194f61d0791c9388a7fdc144ca10e,0x5d80401e067c187a42819df60c24f3c10d370839a09f41e045c4095,0x518040a9708051467d73bd8e5eba62ae3e582fe00e113,0x3012170391a60cfce1cc940a6bc01420010e,0x2867c05d80447b60dacd439dd581e14301271d82af728091,0x6c4085ac0ccf9086e68e3f403c50408e,0x124180802cde8809058d0a2c41de0c5dde6830f933e8768052b1df60ebe098])
(.done 5 [0x34402a180fc31011d1740961,0] [0x385984010da53e4dc9d451395eb1c5e1230e9b49fc1abaf1c8634aa6b0946153c0ae1,0xaf44203e9d7061f4eb87116e6030c9e0838b4a461903b8e81cd40e052c1,0x3cc4f813dd101221c186b703a5f5e071b6a018abcec2d6f5503864305261,0] [8320]))
(.fork 4 15
(.fork 15 2
(.fork 11 1
(.done 5 [0x2e01136ea07136ea083829a45cb98480aa1,0] [0x33b810117a8f880249a7f448ca14dbc28eeaf5b420f393f8071fae710045b13feec0e0e3614863a1,0x4d88100dc9d841a331c88250ab8c1a50ab8c4bd849a073f3dd58659285740b21,0x1c3281036b1960807567a90a2d9dc3a24789571c2130dcad103baf2541d6c4ffba07ff4a6786381,0] [0x670104a132168e070cf97300603a84245c4610be64a19ca5e60d4])
(.done 11 [] [] [0x93cda080e219802462b279034a05dc1f20620e25a,8320,0x302c1c0808d4ff8046bfdc8e40a1fcad60ebdf19a625d,0xbe1020be528008e4123a0d02fe4b20ba83b48779c421c4c49d14e31a,0x38700080353da8a00907bb4206799961457b426c214702e79039ee3df13410f7ae31c,0x334ac10035d708129434320a6b8d9d818e5a3da48211f8f1044d474a50f3813e8425c,0x170de104009c4ff404ed5baabc82366af778c6ffb8d0f09edc8053e0e0,0x387000801ee640a00bdc1742037b1ae1450dc6bc212281f39030dfeef131a4604e31c,0x236c08050b20105e6de403b04b846bb57619c08a783ea9946157,0x15674a04009c4ff404f338411c8215b92958c760f23a709efe0e22e0e0,0x30b301176eae40deb1a028c9818375296c3ddbabe256,0x3c02001c70a165a204c6800498de40432204212e50c314,0x58a8080f27b8a04e5630e0dde1214854c30491ae59044086b921e43ae6318]))
(.done 15 [0] [0x230405603875820e78118082c54009a1,0xc2420062a851d841003c8e247c019085941,0] [8320]))
(.fork 4 6
(.fork 16 9
(.done 5 [0x1bc5101e3880f20b710283b009c1,0] [0xb53850685f0405838f0a370cc8930b6b0718ca521cc739410f13ea0caeb3fc0ac1,0x83015d141b32385cfc10b9f891931203a4406075c6201,0x28280922101d114048c7c8778813a18e394404c684074b406201,0] [0x27ca105126292c8a055cdee2575e5906292c0f1c7002e9afa053])
(.done 16 [0,0] [0x14f143d18417180c60bc820440acd2c4bc770f321c09e1,0x5028b892610581abc0901,0x21688415531483178549d004b1216419a2c0d42f981f5a743a41,0x10b4420554c51062f0a49d0049890b20668b033d69d0f42f9c0a61,0] [0x1251422603223c717ea0952920be909679c0c7901ce,8320]))
(.fork 4 13
(.done 23 [] [] [0x4c1403c0e0c78207e42458a204b28541dc1402030e])
(.done 4 [0,0] [0x5c288048e031341f6c0921,0x5c288048e031341f6c0922,0x1b142f0185e0490190721273600684c6182,0x1b142f0185e0490190721273600684c6183,0,0,0,0] [0x114508b0e1652694a1d2944a72015092171230c,0xd1141a20e325419d481cea41278e906a440c26e30e,8384,0x1a28c41d1419504dda260242b60716309,0x4c1403c0e094c1063c103f2122c51025940c02030e,8320,8512,8448])))))
(.done 14 [0x1bc3083020854395882a03c643680c6787d09c19a1,0,0x2b68300d440101b8f0203203062203c02a2a7287c748900aa1] [0x508740aec319318c494a02fbf20e4d0c4a01,0,0x70c740f4c323458c494a0360ba0f38ac4a01,0x14d96180d3653a4afcd8830074c61fea4e1d3220b12caa6183a811a80ac1,0x2350302a38e97834428b08635da8cb63bc3cdbf41ce4bc0d91fc4a21] [8320]))
(.fork 0 1
(.done 23 [] [] [0x8c7403b6181bba1c448630ab522e1fd80a8276268360111])
(.fork 0 5
(.done 5 [0x5ae1c30570a1a338d4b66c12b85c2e09c4031af708c43b42241,0] [0xaf88f00b014385d41c58bd25820cad2469fdafc62e1bb014d5a540aa1,0xd887199c023702187cf469b7a8b648e0900200a25ec4a01,0,34086913] [0x7c1c1fc8217064881ac482db9823a501b15057cc24c])
(.fork 0 4
(.done 18 [315393,0xf0608a201e021d9815091cb96472401181,0,0xc460130404ac88cc8514700947029628743e811a1] [0xd8803d0e07a2480c72750650904e5007b805981,0,0x22884f916a1239ca00be1877c31316c1b2601181,0x451063434f917424756f05ca00fc30ff0c4961,0x1c301f4405d0622a40a444732a83b2a8d4f0811a1] [0x1a202a121d0c228098468ed0e808e7e48c1c08a])
(.fork 0 2
(.done 23 [] [] [0x3170a0535092fff079c9e42120d606a3950d717b43fffd6092])
(.done 0 [0,0,4397750274] [0,0x11900076c48377450890c78c70c2956a47504ec6506c00a23,0,0,0] [0xa0926e5cb2082e648c10f3380d2c0d86a04b,8320,8640,8384,8448,0x89e500202b09168191a44f6e20bb3d87250d80f8e38b0375c3c2d4,0x3dac48209a802cb01a8e198f9b47c765e76052,8576])))))))
(.fork 10 0
(.fork 2 8
(.fork 0 3
(.done 19 [0x1090c878044c946510016fde0790881cb4039c1,311297,0] [203696162,34613250,0x118e8125c30377429529c616fcc59debc1cdad80f9b1c4a22,0,0] [0x8c74141e1826741042300572de31b3da0a728e275cfc0d1,0x28ce80880403a90c4230050e1462275827c2513519c0d0])
(.fork 0 4
(.done 20 [] [] [0xd0044dd20c899620f96a11728a35da220a1f32151,0x6c093f6862a9832f454225d6c6d47884ccb10ba2e6090,0xd00469c80c783220dccc1186943603f80a5790151,0x4404dc06ba8d904159214a,0xb0124630c602610d0c41a3db8d83370524b6150,0x810040da0c1cf2f2621154fe0d931e6361f44e1759a2e095,0xf01046f21c27718822a9e116b5f8d7523e15f73999c071e093,0x6d808123287230ff0c6df7e0d1021c22c8678d9a97f054c7ee154,0x810040d0821cf38b6210790e0d7bcf635f30ae1735c6e095,0xf0100e56200b97070ef0e10f89f8d5312e1592d1998c72e093,0x3b010af432e9c222101b2c5849c141567a14e,0xa030ec07b205e40df4c2fda10a,0x402040705c317e111f1a8f994dc2c1e08a])
(.done 0 [0,0,0x1c011d01a3445bc2e740922] [204222497,0x8c7804970e06ee861529c68ef5e0cd3a3194ee301d375c5241,34877441,0,0] [8384,8320,0x4e0101b91e03780e124c0cfff849fff0d81361958ea050,0xae80e06851e2345049921c35568e10d80d0171f8c3484ce152])))
(.done 2 [309249,0x43c0a9c342d48940aa96098044111cd00e6f7c3201,0,0x3c905196884917282e24da07385f08e2fec0a41] [0,0,0xc70284bf8184bf8b88508d0f87c59fc744ae068546c180c72c84221,0xc50281f360c0f9b2e156f1a0fbac59065424b1fe14959e888d8340a41] [8320,0x1fc014045471c01b85a24177420b166fc01c642a09a4af3f40e03dc7018113d0117]))
(.done 10 [0,0xd082022906c6284865b002d3c362883981,0] [0,0] [8320,8384,0x7061c2070a5a66c81b21c7,0x3a0206cf1912b7142bec5c7bc43b9c706738e1b2006050])))
(.fork 1 1
(.done 23 [] [] [0x530084cc031afe24a1f8b5e7e321bf85947e18f])
(.fork 1 2
(.done 23 [] [] [0x840d6c028021a008880228b])
(.done 1 [] [] [8448,8384,8320,0x29c0419c00aad541aad5422ad54291]))))
(.fork 3 2
(.fork 1 0
(.done 2 [305153,0x16fe041947c0469f2048fbbe8747347068f278132e9b43281,0,0x1d3010868a1225eac39947d029274c1b88ac09aece43261] [0,0x80e90ac9072445b03b820e1,140325437473,1110929311809] [0x118d00ed8222431247ca20c70c0b661047aa00757de190])
(.done 1 [] [] [8320,0x198082bc084371250f837cdc24d9e18e,0x2c087a04a024e21b28109,0x3fd8101a920c163a82e69b613bba689f16781d3]))
(.done 3 [303105,0] [0,0] [8320,8384])))
(.fork 9 1
(.done 23 [] [] [0x3a1c9c58b214ee29a20f46089])
(.done 9 [0] [0x305a090c88c0842,0,0] [8320,8384])))
(.fork 8 3
(.fork 3 2
(.fork 1 0
(.fork 2 8
(.fork 17 1
(.fork 12 4
(.done 21 [0xc028948820d1470c2f6180981,0,0x52a82822bb1c06fbf042f474686cba45a1fa40a510ac02a49a61e043403281] [0x146c0a0b2b8e082b51437c7c39786a166289412be190395e403261,0,35405825] [0x65051c9c513ea08e9c16792865c1424ba004e])
(.fork 12 3
(.done 13 [0x2b83142011c6823260639d45ba0c2baac0c4cc39a1,0x14c3182c61becca7f81b4600b7ac6ca6c5dc5c39a1,0x2b83142011c6823260639d45ba0c2c4cc3f55c09a1,0] [0x34300404609bf4289bf45917fc4c89380eb6bc16b6bc1a21,0x14f0c08d8282463a0fa80982f186af4130cc175c7c39e1,0x50308a8918218f1c0743c4181,0x88300a106185e82985e85abbfc4b2d28132d281c89380a21,0] [0x8a180fa7411c0414e10a1230a76092d62e4501cd])
(.done 12 [311298,0,0] [0,0,0x122403430808c4020a8042ec040981] [8320,8384,0x2f4c1819bc1d0a3041c5e7a8b367c031595284e12f0053,0x5a99d023361818a7041ba1c2ca2418c40a3005271d058efec213])))
(.done 17 [307202,0,0] [0] [8320,0x5629b0378c20654824fffb150d5581935401ea2ca192]))
(.fork 2 11
(.done 23 [] [] [0xbc104430a3fc625ba003b2b808f])
(.done 2 [307201,4701859841,0,36732929] [0,35141634,0,0] [8384,0x3a105c428dbc0954c264d404d,8320])))
(.fork 1 1
(.done 23 [] [] [0x7e008167e1c167e201afe241de00d28fe1600fe291])
(.done 1 [] [] [8384,8320,0xbcc08a04857dec0681389c8621cf,0x29f8040350a08a3918168e4662731d801d5])))
(.done 3 [301057,0] [0,34349057] [8320]))
(.done 8 [17697422444577,0] [0,0] [8384,8320])))
(.fork 7 1
(.done 22 [] [] [0x16e206e614f880d2f606b780b0561305650d,0x5853d2894094c22f81830fb40c8,0x167e58649e14c7860d3a8605995052179e464d5e4e8a9e111])
(.done 7 [] [] [8384,8320])))
(.fork 6 4
(.done 23 [] [] [0x72a16840f0991248b70e6b83414852a08a])
(.done 6 [294913,0] [0,0,0] [0x4040341c118a05655d10279e325a8198e40b,8320,8384])))

def groups : List Rect.Block := [g35,.fixed Wheel.row13,g22,g24,g44,g27,g19,.fixed [(⟨0,0,1,0,4,0,0,0⟩,⟨12,2,0,0,0,4,0,35⟩),(⟨0,6,1,0,0,0,0,0⟩,⟨8,0,0,0,0,0,0,35⟩)],g26,g41,g25,.fixed Wheel.row18,g21,g37,g34,g43,g42,g40,g33,g39,.fixed Wheel.row15,g31,.fixed [(⟨8,0,1,0,0,0,0,0⟩,⟨0,6,0,0,0,0,0,86⟩),(⟨0,0,1,0,8,0,0,0⟩,⟨20,6,0,0,0,8,0,86⟩),(⟨0,10,1,0,0,0,0,0⟩,⟨12,0,0,0,0,0,0,86⟩)]]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,2,0,0,0,0⟩),weak (⟨2,1,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨2,1,1,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,3,0,0,0,1,0,1⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨0,0,0,0,0,1,0,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Frame a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))
    · exact supply35 u ht hr
    · exact u.paid.p13
    · exact supply22 u ht hr
    · exact supply24 u ht hr
    · exact supply44 u ht hr
    · exact supply27 u ht hr
    · exact supply19 u ht hr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.G8
    · exact supply26 u ht hr
    · exact supply41 u ht hr
    · exact supply25 u ht hr
    · exact u.paid.p18
    · exact supply21 u ht hr
    · exact supply37 u ht hr
    · exact supply34 u ht hr
    · exact supply43 u ht hr
    · exact supply42 u ht hr
    · exact supply40 u ht hr
    · exact supply33 u ht hr
    · exact supply39 u ht hr
    · exact u.paid.p15
    · exact supply31 u ht hr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.G10
  have ht0 : Terms (params a b q α β i H L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.ctx.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xa
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.rb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.yr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.il
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.ctx.h.hl
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using (show 8 ≤ a by have := u.ctx.h.ha;omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.it
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.lo
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.hi
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.up ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameUp ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.lt
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.large
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.WheelK01
