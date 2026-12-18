import Conjectures.Erdos.P811V2.M07
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section

namespace dL.Quick45
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1f76fdebf7efde7f7bfdf7ff9ffefffdffcfffefffbffefffffffffff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 45 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 45 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 45 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 45)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick45

namespace dL.Quick110
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1fe67fabfeeffe6ffbbff7fe9ffaffedffcfffebffaffefffdfffffff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 110 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 110 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 110 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 110)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick110

namespace dL.Quick121
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1f7e7debf7cfdf6f7ebdf3ffdfffbffcffe7ffebffaffefffdfffffff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 121 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 121 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 121 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 121)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick121

namespace dL.Quick122
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1fee7fabfecfff6ffebff3fedffbbfecffe7ffebffaffefffdfffffff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 122 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 122 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 122 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 122)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick122

namespace dL.Quick617
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1f7e3debf7efdf6f7fbdf7ffdf7ffdfdffefffeb7fadfefffdfffbfff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 617 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 617 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 617 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 617)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick617

namespace dL.Quick760
open dM dM.Num
def row (i : Fin 15) : Nat := (0x1ffe3feaffcfff67febff37fdf7fbdfcffe7ffe97fadfedffcfffbfff >>> (15*i.val)) &&& 32767
theorem row_eq : ∀ i : Fin 15, row i = je 760 i := by decide +kernel
def fold (u : Nat) : List (Fin 15) → Nat
  | [] => 32767
  | i :: is => if u.testBit i.val then row i &&& fold u is else fold u is
lemma fold_eq (u : Nat) (is : List (Fin 15)) : fold u is = zH 760 u is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fold, zH, row_eq, ih]
def pair (u : Nat) : Nat := fold u (List.finRange 15)
def accepts (d : Guarded) (u : Nat) : Bool :=
  let v := pair u
  if (pair v == u) && lB 760 u v && djG d u v then
    match Xq d.primary u with
    | none => false
    | some l => l.u == u && l.v == v && bwS d l
  else true
def targets (xs : List Nat) : Nat :=
  iF.bits (xs.flatMap fun u => (List.finRange 15).map fun i => row i &&& u)
theorem verify {d : Guarded} {xs : List Nat} (hd : d.root = 760)
    (hc : xs.all (accepts d) = true)
    (ht : targets xs &&& d.primary.stateBits = targets xs) :
    xs.all (aO d) = true := by
  have hp : pair = kH d.root := by rw [hd]; exact funext fun u => fold_eq u _
  have h : accepts d = cfq d := by
    funext u
    simp only [accepts, cfq, hp, hd]
    rfl
  have ht' : targets xs = guardTargets d xs := by
    simp only [targets, guardTargets, row_eq, hd]
  exact guardAll d xs (by rwa [← h]) (by rwa [← ht'])
end dL.Quick760
end
end
