import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelBulk
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelK01

namespace RedBOneOutsideHighValuationAux.Empty.Grid.SlimDown10
open PairBudget Interpolation Packed

structure S10 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace S10

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : S10) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false false 2 2 0 g.k 1 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (beforeAny true) (idx g.Y)) &&
    (idx g.U).all (span (afterAny false g.k) (idx g.Z)))

def block (g : S10) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : T ≤ L)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (g : S10) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact pruneAny u.toPlain (lo:=true) hl (up:=false) ht
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=false) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end S10

end RedBOneOutsideHighValuationAux.Empty.Grid.SlimDown10

namespace RedBOneOutsideHighValuationAux.Empty.Grid.SlimDown11
open PairBudget Interpolation Packed

structure S11 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace S11

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : S11) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false false 2 2 0 g.k 2 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (beforeAny true) (idx g.Y)) &&
    (idx g.U).all (span (afterAny false g.k) (idx g.Z)))

def block (g : S11) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : T ≤ L)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (g : S11) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact pruneAny u.toPlain (lo:=true) hl (up:=false) ht
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=false) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end S11

end RedBOneOutsideHighValuationAux.Empty.Grid.SlimDown11

namespace RedBOneOutsideHighValuationAux.Empty.Grid.SlimUp00
open PairBudget Interpolation Packed

structure S00 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace S00

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : S00) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 1 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier false o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (beforeAny false) (idx g.Y)) &&
    (idx g.U).all (span (afterAny true g.k) (idx g.Z)))

def block (g : S00) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (g : S00) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact pruneAny u.toPlain (lo:=false) hl (up:=true) ht
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=false) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end S00

end RedBOneOutsideHighValuationAux.Empty.Grid.SlimUp00

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone02
open PairBudget Interpolation Packed

structure C02 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C02

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : C02) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 1 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 2) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C02) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 2*β ≤ i) (hI : i ≤ 3*β)
    (g : C02) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C02

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone02

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone12
open PairBudget Interpolation Packed

structure C12 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C12

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : C12) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 2 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 2) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C12) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 2*β ≤ i) (hI : i ≤ 3*β)
    (g : C12) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C12

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone12

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone04
open PairBudget Interpolation Packed

structure C04 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C04

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : C04) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 1 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 4) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C04) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 4*β ≤ i) (hI : i ≤ 5*β)
    (g : C04) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C04

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone04

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone14
open PairBudget Interpolation Packed

structure C14 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C14

def idx (s : List ℕ) : List Index :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048⟩

def poly (s : List ℕ) : List Term :=
  s.map fun t => ⟨t % 64,t / 64 % 32,t / 2048 % 8,
    if t / 16384 % 2 = 0 then (t / 32768 : ℕ) else -((t / 32768 : ℕ) : ℤ)⟩

def ok (g : C14) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 2 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 4) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C14) := rows (idx g.Y) (idx g.Z) false g.k 0 g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 4*β ≤ i) (hI : i ≤ 5*β)
    (g : C14) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C14

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone14

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone03
open PairBudget Interpolation Packed

structure C03 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C03

abbrev idx := Rect.idx
abbrev poly := Rect.poly

def ok (g : C03) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 1 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 3) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C03) := Rect.grid (idx g.Y) (idx g.Z) g.k g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 3*β ≤ i) (hI : i ≤ 4*β)
    (g : C03) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block.list := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  have he : g.block.list = rows (idx g.Y) (idx g.Z) false g.k 0 g.z := by
    simp [block,Rect.grid,Rect.Block.list,Rect.box,rows,List.flatMap_map,Function.comp_def]
    rfl
  rw [he]
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C03

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone03

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone13
open PairBudget Interpolation Packed

structure C13 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  Y : List ℕ
  Z : List ℕ
  k : ℕ
  z : ℕ
  P : ℕ
  R : ℕ

namespace C13

abbrev idx := Rect.idx
abbrev poly := Rect.poly

def ok (g : C13) : Bool :=
  (valid (poly g.f) (idx g.W) (idx g.U) false true 2 2 0 g.k 2 0 g.z g.P g.R &&
    ((idx g.W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty) &&
  ((idx g.O).all (span (before 3) (idx g.Y)) &&
    (idx g.U).all (span (after g.k) (idx g.Z)))

def block (g : C13) := Rect.grid (idx g.Y) (idx g.Z) g.k g.z

lemma feed {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 3*β ≤ i) (hI : i ≤ 4*β)
    (g : C13) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block.list := by
  unfold ok at hv
  obtain ⟨hw,hp⟩ := (Bool.and_eq_true _ _).mp hv
  have he : g.block.list = rows (idx g.Y) (idx g.Z) false g.k 0 g.z := by
    simp [block,Rect.grid,Rect.Block.list,Rect.box,rows,List.flatMap_map,Function.comp_def]
    rfl
  rw [he]
  exact prune u.toPlain hl ht hK hI
    (idx g.O) (idx g.U) (idx g.Y) (idx g.Z) g.k 0 g.z hp
    (shorter u.toPlain hr (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k 0 g.z g.P g.R hw)

end C13

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone13

namespace RedBOneOutsideHighValuationAux.Empty.Grid.ZBand01
open PairBudget Interpolation Packed

structure B01 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  F : List ℕ
  V : List ℕ
  k : ℕ
  r : ℕ
  z : ℕ
  P : ℕ
  R : ℕ
  X : ℕ
  D : ℕ

namespace B01

abbrev idx := Rect.idx
abbrev poly := Rect.poly

def test (g : B01) (f W : List ℕ) (s P R : ℕ) :=
  valid (poly f) (idx W) (idx g.U) false true 0 2 2 g.k s g.r g.z P R &&
    ((idx W).all fun w => (idx g.O).any fun o => earlier false o w) && !(idx g.O).isEmpty

def ok (g : B01) := g.test g.f g.W 1 g.P g.R && g.test g.F g.V 2 g.X g.D
def block (g : B01) := gridTwo (idx g.O) (idx g.U) g.k g.r g.z

lemma feed {a b q α β i T L : ℕ} (u : Context a b q α β i T L 0 2 false 2)
    (hl : β ≤ α) (ht : L ≤ T) (hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (g : B01) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block.list := by
  have he : g.block.list = rows (idx g.O) (idx g.U) false g.k g.r g.z := by
    simp [block,gridTwo,Rect.Block.list,Rect.box,rows,List.flatMap_map,Function.comp_def]
    rfl
  rw [he]
  unfold ok at hv
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp hv
  rcases hr with h|h
  · exact shorter u (s:=1) (.inl ⟨rfl,h⟩) (up:=true) ht (lo:=false) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k g.r g.z g.P g.R h1
  · exact shorter u (s:=2) (.inr ⟨rfl,h⟩) (up:=true) ht (lo:=false) hl
      (poly g.F) (idx g.V) (idx g.O) (idx g.U) g.k g.r g.z g.X g.D h2

end B01

end RedBOneOutsideHighValuationAux.Empty.Grid.ZBand01

namespace RedBOneOutsideHighValuationAux.Empty.Grid.ZBand11
open PairBudget Interpolation Packed

structure B11 where
  f : List ℕ
  W : List ℕ
  O : List ℕ
  U : List ℕ
  F : List ℕ
  V : List ℕ
  k : ℕ
  r : ℕ
  z : ℕ
  P : ℕ
  R : ℕ
  X : ℕ
  D : ℕ

namespace B11

abbrev idx := Rect.idx
abbrev poly := Rect.poly

def test (g : B11) (f W : List ℕ) (s P R : ℕ) :=
  valid (poly f) (idx W) (idx g.U) false true 0 2 2 g.k s g.r g.z P R &&
    ((idx W).all fun w => (idx g.O).any fun o => earlier true o w) && !(idx g.O).isEmpty

def ok (g : B11) := g.test g.f g.W 1 g.P g.R && g.test g.F g.V 2 g.X g.D
def block (g : B11) := gridTwo (idx g.O) (idx g.U) g.k g.r g.z

lemma feed {a b q α β i T L : ℕ} (u : Context a b q α β i T L 0 2 false 2)
    (hl : α ≤ β) (ht : L ≤ T) (hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1)
    (g : B11) (hv : g.ok=true) :
    options (params a b q α β i T L) g.block.list := by
  have he : g.block.list = rows (idx g.O) (idx g.U) false g.k g.r g.z := by
    simp [block,gridTwo,Rect.Block.list,Rect.box,rows,List.flatMap_map,Function.comp_def]
    rfl
  rw [he]
  unfold ok at hv
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp hv
  rcases hr with h|h
  · exact shorter u (s:=1) (.inl ⟨rfl,h⟩) (up:=true) ht (lo:=true) hl
      (poly g.f) (idx g.W) (idx g.O) (idx g.U) g.k g.r g.z g.P g.R h1
  · exact shorter u (s:=2) (.inr ⟨rfl,h⟩) (up:=true) ht (lo:=true) hl
      (poly g.F) (idx g.V) (idx g.O) (idx g.U) g.k g.r g.z g.X g.D h2

end B11

end RedBOneOutsideHighValuationAux.Empty.Grid.ZBand11

namespace RedBOneOutsideHighValuationAux.Empty.Grid
open PairBudget Interpolation Packed

structure LateRow where
  O : List ℕ
  U : List ℕ
  k : ℕ
  d : ℕ
  z : ℕ

namespace LateRow

def block (g : LateRow) : Rect.Block :=
  onWheel (Rect.idx g.O) (Rect.idx g.U) g.k g.d g.z

def check (g : LateRow) (s : ℕ) (f W : List ℕ) (P R : ℕ) : Bool :=
  (decide (g.k ≤ 8) && (Rect.idx g.U).all (fun t => decide (t.h ≤ g.k))) &&
  (valid (Rect.poly f) (Rect.idx W) (Rect.idx g.U) true true 2 1 1 g.k s g.d g.z P R &&
    ((Rect.idx W).all fun w => (Rect.idx g.O).any fun o => earlier true o w) &&
    !(Rect.idx g.O).isEmpty)

def Ok (g : LateRow) (s : ℕ) : Prop :=
  ∃ f W P R, g.check s f W P R = true

lemma supply {a b q α β i T L H s : ℕ} {g : LateRow}
    (u : Later a b q α β i T L H) (ht : L ≤ T)
    (hr : (s=1 ∧ q^(min α β) ∣ b-a) ∨ (s=2 ∧ q^(min α β) ∣ a+b+1))
    (h : g.Ok s) : options (params a b q α β i H L) g.block.list := by
  obtain ⟨f,W,P,R,h⟩ := h
  unfold check at h
  obtain ⟨h,hv⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hk,hc⟩ := (Bool.and_eq_true _ _).mp h
  exact moveWheel u.ctx (Rect.idx g.O) (Rect.idx g.U) g.k g.d g.z H
    (of_decide_eq_true hk) hc
    (shorter u.ctx hr (up:=true) ht (lo:=true) u.hl
      (Rect.poly f) (Rect.idx W) (Rect.idx g.O) (Rect.idx g.U) g.k g.d g.z P R hv)

end LateRow

end RedBOneOutsideHighValuationAux.Empty.Grid

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed

def g131 : LateRow := ⟨[256,197,139,2176,2115,2057,4096],[4608,2624,640,4232,389,6593,2185,4546,6342,2499],3,5,108⟩
def g50 : LateRow := ⟨[128,2048],[2114,256],1,1,4⟩
def g88 : LateRow := ⟨[320,260,201,141,82,2177,2118,2059,4096],[832,2816,4800,6784,2188,770,6470,2691,330,4612],3,7,159⟩
def g271 : LateRow := ⟨[261,2178,4096],[390,2500,4610,2375,4485,4360],2,5,15⟩
def g250 : LateRow := ⟨[192,130,70,9,2048],[512,2496,387,73,2245],1,5,34⟩
def g98 : LateRow := ⟨[256,199,2176,2117,4096],[640,6656,6154,578,2625,2374,4672,4421,4170,6468],3,5,76⟩
def g240 : LateRow := ⟨[260,2177,4096],[2499,4609,4421],2,4,13⟩
def g211 : LateRow := ⟨[256,199,2176,2117,4096],[6656,4672,6154,6594,4421,2688,515],3,5,65⟩
def g113 : LateRow := ⟨[320,261,202,144,2240,2178,2120,2062,4096],[6784,4800,2816,832,6408,4424,2440,456,6659,4675,2691,707,6220,4236,2252],3,7,199⟩
def g300 : LateRow := ⟨[192,131,71,11,2112,2050],[4480,2496,323],2,4,44⟩
def g140 : LateRow := ⟨[192,131,71,11,2049],[2496,512,4481,2434,10,387],2,5,54⟩
def g119 : LateRow := ⟨[320,262,204,2240,2180,2122,4160,4098],[2816,832,6785,519,2754,6158,4362,6597,2566,4801,770,4174,6409,2378,4613],3,7,167⟩
def g226 : LateRow := ⟨[256,199,2176,2117,4096],[2688,704,6720,516,6532,6344,4673,6156,4485,4297,2626,2438],3,6,87⟩
def g135 : LateRow := ⟨[256,194,135,2112,2053],[512,4544,4230,2497,2183,450],2,4,42⟩
def g26 : LateRow := ⟨[192,131,2049],[384,4226,2305],2,2,9⟩
def g317 : LateRow := ⟨[128,2048],[4228,4416],2,3,11⟩
def g320 : LateRow := ⟨[129,70,2048],[4165,4353,2180,2368,195],2,3,21⟩
def g143 : LateRow := ⟨[192,132,72,2112,2050],[4480,2496,2119,449,4229],2,4,48⟩
def g108 : LateRow := ⟨[320,259,201,143,2176,2118,2060,4096],[768,2752,4736,6720,6469,580,2250,2564,4234,4548,329],3,6,144⟩
def g158 : LateRow := ⟨[256,194,135,2112,2053],[4544,2560,4167,576],2,4,43⟩
def g19 : LateRow := ⟨[129,68,2048],[2116,131,2304],1,2,8⟩
def g129 : LateRow := ⟨[320,258,199,140,2176,2117,2059,4096],[704,4673,6720,2375,4422,6469,2124,4171,6218,642,2689,391],3,6,147⟩
def g236 : LateRow := ⟨[256,200,2176,2118,4096],[6656,640,4672,2625,515,6280,4170,6594,4484,2374],3,5,84⟩
def g192 : LateRow := ⟨[256,195,136,2176,2114,2055,4096],[4544,2560,4356,450,6529,6152,2246],3,4,76⟩
def g224 : LateRow := ⟨[256,194,136,2112,2054],[6592,576,6404,388,2247,2498,4106,4357,4608,6216],3,5,82⟩
def g170 : LateRow := ⟨[256,194,134,75,2112,2052],[576,4608,2058,4168,451,2561],2,5,45⟩
def g169 : LateRow := ⟨[256,195,136,2113,2054],[4544,2560,576,4230,6529],3,4,69⟩
def g207 : LateRow := ⟨[256,198,2176,2117,4096],[6592,4608,6530,388,2624,4357],3,4,56⟩
def g215 : LateRow := ⟨[256,195,136,2113,2054],[2560,4230,513,6592],3,4,71⟩
def g213 : LateRow := ⟨[256,200,2176,2118,4096],[4672,2688,6657,515,4484,6280],3,5,75⟩
def g209 : LateRow := ⟨[256,198,2176,2116,4096],[576,4608,4294,2561,6593],3,4,52⟩
def g196 : LateRow := ⟨[193,134,2112,2053],[6528,512,4544,2371,6340,4167],3,4,58⟩
def g239 : LateRow := ⟨[257,2176,4096],[6340,2560,6278,4482,2372,576],3,3,10⟩
def g173 : LateRow := ⟨[256,194,134,75,2112,2053],[576,4608,2121,451,4231,2561],2,5,54⟩
def g307 : LateRow := ⟨[128,67,7,2048],[4352,4164,257,6,2242],2,3,31⟩
def g121 : LateRow := ⟨[193,134,75,2112,2052],[4544,2560,576,4231,2184,4482,2435,388],2,5,57⟩
def g180 : LateRow := ⟨[192,133,74,2112,2051],[6464,4480,2496,512,6402,2245,4355],3,4,54⟩
def g302 : LateRow := ⟨[193,133,73,2112,2052],[512,4544,2434],2,4,42⟩
def g92 : LateRow := ⟨[192,132,73,2112,2050],[4480,2182,4229,449,2496,198],2,4,47⟩
def g74 : LateRow := ⟨[256,196,140,2113,2057],[704,516,2688,328,2500,4672,2312,4484,6656,2124,4296,6468,4108],3,6,111⟩
def g205 : LateRow := ⟨[256,197,2176,2115,4096],[6592,576,4608,4231,2498,6467],3,4,42⟩
def g60 : LateRow := ⟨[192,130,70,10,2048],[512,2496,10,4417,2245,387],2,5,51⟩
def g244 : LateRow := ⟨[192,131,70,10,2048],[2432,4416,449,2181],2,4,45⟩
def g318 : LateRow := ⟨[128,71,2048],[4229,4104,2244,384,4417,259],2,4,26⟩
def g132 : LateRow := ⟨[257,199,141,2176,2117,2059,4096],[704,6720,6469,4422,2375,328,6218,4171,4736,2124,2689,642],3,6,139⟩
def g45 : LateRow := ⟨[192,2112],[384,2306,4228],2,2,5⟩
def g323 : LateRow := ⟨[128,71,2048],[2180,4416,4165],2,3,18⟩
def g200 : LateRow := ⟨[256,198,140,2176,2116,2058,4096],[2688,6720,704,2249,4673,6218,2563,4108,453,6532,4422],3,6,110⟩
def g286 : LateRow := ⟨[129,68,7,2048],[2368,384],1,3,18⟩
def g309 : LateRow := ⟨[128,69,2048],[4352],2,2,15⟩
def g150 : LateRow := ⟨[192,131,72,13,2049],[576,2560,514,326,2435,4544,138,2247,4356],2,6,85⟩
def g281 : LateRow := ⟨[256,200,2176,2117,4096],[4672,2688,704,4610,2626,6281,642,4297,2313,6469,4485,2501,6156,517,4172,6657],3,6,101⟩
def g89 : LateRow := ⟨[320,260,201,142,2240,2178,2118,2059,4096],[2752,4736,6720,4548,2187,6469,4108,769,2690,329],3,6,159⟩
def g303 : LateRow := ⟨[129,67,6,2048],[2304,320,2179,132,4289],2,3,30⟩
def g145 : LateRow := ⟨[192,132,73,13,2112,2050],[4544,136,2246,450,4356,2560],2,5,52⟩
def g78 : LateRow := ⟨[129,69,9,2048],[448,2432,71,4416],2,4,40⟩
def g156 : LateRow := ⟨[192,131,72,2049],[4416,2432,385],2,3,24⟩
def g179 : LateRow := ⟨[256,194,136,2112,2054],[6528,4544,2560,450,4230,6403],3,4,59⟩
def g49 : LateRow := ⟨[130,2048],[2368,259,2243,2118],1,3,10⟩
def g299 : LateRow := ⟨[192,131,70,2049],[4416,2432],2,3,24⟩
def g151 : LateRow := ⟨[192,130,70,10,2048],[2433,449,261,4480,73,4292,2308],2,5,62⟩
def g115 : LateRow := ⟨[320,261,203,144,2240,2179,2121,2062,4097],[832,2816,4800,6784,6659,268,2252,4236,519,6220,2503,4487,770,6471,2754,4738],3,7,215⟩
def g321 : LateRow := ⟨[192,130,73,2112,2050],[4480,2182,2370,4167,4355,197,385],2,4,32⟩
def g172 : LateRow := ⟨[256,195,137,2113,2055],[2560,576,6592,4356,2120],3,4,72⟩
def g253 : LateRow := ⟨[131,2048],[2305,2243,196,2181],1,3,8⟩
def g190 : LateRow := ⟨[192,133,75,2112,2052],[2496,6528,512,4418,2308],3,4,52⟩
def g109 : LateRow := ⟨[193,134,75,2112,2052],[576,2560,4544,200,2184,4168,451,2435,4419],2,5,63⟩
def g203 : LateRow := ⟨[256,194,135,77,2112,2053],[2560,6592,576,2435,4545,2184,4294,6404,388],3,5,89⟩
def g176 : LateRow := ⟨[129,69,9,2048],[384,4416,2369,4228,71,322,2181],2,4,47⟩
def g185 : LateRow := ⟨[256,197,139,2176,2115,2057,4096],[6656,4672,4108,6594,2688,4547,6406,641,2500,4359,6218,453,2312],3,6,128⟩
def g248 : LateRow := ⟨[129,68,7,2048],[2368,448,134,2243],1,4,25⟩
def g214 : LateRow := ⟨[256,195,136,77,2113,2054],[4608,2624,4294,6593,577,2058],3,5,82⟩
def g171 : LateRow := ⟨[256,194,135,77,2112,2053],[6592,4608,4168,6341,451,2624,2058],3,5,62⟩
def g335 : LateRow := ⟨[256,194,134,74,2112,2052],[4480,576,2497,4355],2,4,43⟩
def g22 : LateRow := ⟨[128,66,5,2048],[68,256,2240],1,2,17⟩
def g290 : LateRow := ⟨[192,130,69,9,2048],[4352,2368,384,2054,4290],2,3,34⟩
def g164 : LateRow := ⟨[192,133,74,2112,2051],[4480,2496,512,6465,2182,4355],3,4,58⟩
def g230 : LateRow := ⟨[256,195,138,2113,2056],[4608,2310,6279,4169,2624,6593,514,4483],3,5,80⟩
def g154 : LateRow := ⟨[192,132,73,14,2112,2050],[576,75,2310,4545,2122,4357,514,326,2561],2,6,79⟩
def g191 : LateRow := ⟨[256,194,136,77,2113,2054],[6592,576,4608,2184,6467,2561,4357,451],3,5,90⟩
def g147 : LateRow := ⟨[256,199,142,2176,2116,2060,4096],[2688,704,2124,6720,516,6281,2375,4673,4234,6532,328,2626,4485],3,6,109⟩
def g80 : LateRow := ⟨[192,132,72,12,2049],[576,73,2560,4481],2,5,45⟩
def g21 : LateRow := ⟨[128,66,4,2048],[2240,256],1,2,13⟩
def g68 : LateRow := ⟨[193,136,2112,2053],[576,2560,4544,514,326,2498,2310,2122,4482,4294],2,5,51⟩
def g305 : LateRow := ⟨[256,194,135,2112,2052],[4480,2496,512],2,3,33⟩
def g168 : LateRow := ⟨[256,195,136,2113,2054],[2560,576,4167,6592],3,4,70⟩
def g325 : LateRow := ⟨[192,132,72,12,2049],[4480,576,262,2560,4292],2,5,59⟩
def g329 : LateRow := ⟨[192,132,72,12,2049],[4480,576,2560,4355,199],2,5,59⟩
def g332 : LateRow := ⟨[192,132,72,12,2049],[4480,576,2560,325],2,5,44⟩
def g124 : LateRow := ⟨[320,258,199,141,2176,2117,2059,4096],[2688,704,6720,2375,4673,328,2626,6281,579,4234,6532,2187,4485],3,6,148⟩
def g216 : LateRow := ⟨[256,199,2176,2117,4096],[4608,2624,451,4357,6593],3,4,61⟩
def g175 : LateRow := ⟨[256,194,136,2112,2054],[6528,4544,2560,450,6466,4167],3,4,60⟩
def g333 : LateRow := ⟨[192,131,71,11,2049],[4416,512,2496],2,4,30⟩
def g330 : LateRow := ⟨[193,133,73,12,2112,2050],[576,2560,4544,514],2,5,63⟩
def g247 : LateRow := ⟨[256,195,136,78,19,2112,2053],[2816,4800,833,4424,18,645,2754,457,2566,4675,269,2378],2,9,141⟩
def g160 : LateRow := ⟨[256,195,136,2113,2054],[4544,2560,576,2246,4482],2,4,47⟩
def g174 : LateRow := ⟨[192,133,74,15,2112,2051],[6528,4544,2560,2246,4356,576,6466,199],3,5,81⟩
def g235 : LateRow := ⟨[259,2176,4096],[2499,4672,4358],2,4,17⟩
def g101 : LateRow := ⟨[257,202,2176,2120,4096],[6656,4672,2688,6531,6280,704,453,2500,4547,4296],3,5,81⟩
def g324 : LateRow := ⟨[192,131,71,11,2049],[2496,4480,576,2371,136],2,5,60⟩
def g328 : LateRow := ⟨[192,131,71,10,2048],[2432,4416,512,2244],2,4,43⟩
def g297 : LateRow := ⟨[129,69,9,2048],[4416,258],2,3,28⟩
def g81 : LateRow := ⟨[256,194,134,74,2112,2051],[2496,4480,513,2434,4355],2,4,37⟩
def g111 : LateRow := ⟨[320,258,200,142,2176,2118,2060,4096],[2689,4673,6657,266,2250,4234,6218,517,2501,4485,6469,768],3,6,154⟩
def g268 : LateRow := ⟨[256,200,2176,2118,4096],[2752,6596,392,6283,2314,4549,6784,580,4236,6471,2502,4737,768,6158,4424,2690],3,7,106⟩
def g275 : LateRow := ⟨[256,202,2176,2119,4096],[2752,768,6784,4737,455,4236,2690,6471,643,4424,6659,2377,6158,4612,2565,6346],3,7,116⟩
def g327 : LateRow := ⟨[192,131,70,9,2048],[2432,4416,512],2,4,43⟩
def g55 : LateRow := ⟨[192,130,71,11,2048],[512,2496,387,136,2308,4480],2,5,59⟩
def g54 : LateRow := ⟨[192,131,71,12,2049],[2560,75,326,577,2247,2498],1,6,43⟩
def g159 : LateRow := ⟨[256,196,137,2176,2114,2055,4096],[576,4608,262,2561],2,4,42⟩
def g208 : LateRow := ⟨[256,198,2176,2117,4096],[6656,640,4672,6154,2625,452,6594,4421],3,5,65⟩
def g295 : LateRow := ⟨[192,133,73,2112,2051],[2496,512,4481,2182],2,4,46⟩
def g223 : LateRow := ⟨[256,194,137,2112,2055],[6592,576,4608,4357,4106,6467,6216,451,2561,2310],3,5,78⟩
def g202 : LateRow := ⟨[256,195,137,2113,2055],[4544,2560,4356,6152,450,2246,6529],3,4,76⟩
def g273 : LateRow := ⟨[256,203,2176,2120,4096],[6784,768,6158,4424,2690,455,6346,4612,2377,643,6534,4800,4299,2565,6722],3,7,115⟩
def g166 : LateRow := ⟨[256,194,135,76,2112,2053],[6528,4544,2560,387,6277],3,4,64⟩
def g195 : LateRow := ⟨[256,195,137,2176,2114,2055,4096],[2560,450,6152,2246,4419,6592],3,4,73⟩
def g75 : LateRow := ⟨[256,196,138,2176,2114,2056,4096],[704,328,2688,2500,2312,2124,4672,4484,4296,579],2,6,89⟩
def g316 : LateRow := ⟨[128,72,2049],[4481,4356,4231,323,2496,4106],2,5,32⟩
def g219 : LateRow := ⟨[129,69,10,2048],[4416,259,2181,71,2432,4354],2,4,43⟩
def g95 : LateRow := ⟨[256,196,139,2176,2114,2057,4096],[6592,4608,2624,640,389,2436,4483,6530,2185,4232,6279],3,5,101⟩
def g149 : LateRow := ⟨[192,132,73,2112,2050],[4480,2496,449,4292,2182],2,4,40⟩
def g177 : LateRow := ⟨[192,130,70,10,2048],[4416,2432,385,134,2244,4354],2,4,46⟩
def g163 : LateRow := ⟨[192,133,74,2112,2051],[2496,512,6528,2119,4355],3,4,62⟩
def g234 : LateRow := ⟨[256,201,2176,2119,4096],[6720,704,4736,4297,6407,2438,4548,579,6658,2689,6219],3,6,100⟩
def g284 : LateRow := ⟨[256,197,141,2176,2114,2058,4096],[6280,704,4484,2688,6468,4672,6656,2187,391,4171,2375,579,4359,2563],3,6,125⟩
def g283 : LateRow := ⟨[256,201,2176,2118,4096],[6656,2688,704,6594,2626,642,6156,4172,6469,4485,2501,517,6344,4360,2376,392,4673],3,6,113⟩
def g79 : LateRow := ⟨[192,132,72,12,2049],[4480,576,4418,136,2560],2,5,53⟩
def g288 : LateRow := ⟨[129,69,8,2048],[4352,2368,384],2,3,31⟩
def g249 : LateRow := ⟨[192,130,69,8,2048],[512,2433,10,387],1,5,31⟩
def g36 : LateRow := ⟨[128,68,2048],[384,259,2369,2056,134,2244],1,4,14⟩
def g298 : LateRow := ⟨[129,69,2048],[4352,257],2,2,17⟩
def g65 : LateRow := ⟨[192,130,71,13,2048],[576,4481,2184,2372,2560,75,263,451,4356],2,6,63⟩
def g118 : LateRow := ⟨[320,259,202,145,2240,2178,2120,2063,4096],[6848,4864,2253,2880,457,6723,2692,4300,6535,896,2504,4112,4739,6347,708,4551],3,8,155⟩
def g322 : LateRow := ⟨[128,70,2048],[4102,132,4416],2,3,22⟩
def g246 : LateRow := ⟨[256,195,136,78,20,2112,2053],[2816,4800,4424,833,645,457,269,2754,81,2566,2378,2190,4675],2,9,142⟩
def g41 : LateRow := ⟨[128,71,2048],[4416,322,134,2432,2244,2056,4354,4166],2,4,29⟩
def g238 : LateRow := ⟨[256,203,2176,2120,4096],[2688,578,6720,4233,6406,2437,4610],3,5,61⟩
def g212 : LateRow := ⟨[256,199,2176,2117,4096],[4672,6154,4421,6657,452,2688],3,5,67⟩
def g201 : LateRow := ⟨[256,194,136,2112,2054],[6528,512,4544,2120,6403,2497,4293,387],3,4,64⟩
def g331 : LateRow := ⟨[192,132,72,11,2049],[4480,576,199,2560],2,5,58⟩
def g29 : LateRow := ⟨[192,130,70,10,2048],[2180,384,2368,4352,259],2,3,24⟩
def g27 : LateRow := ⟨[192,131,70,9,2048],[322,384,2368,4352,2117],2,3,41⟩
def g314 : LateRow := ⟨[64,5],[2116,2241,2054,131],1,3,17⟩
def g312 : LateRow := ⟨[128,69,2048],[4352,4290,4102,132,2368],2,3,23⟩
def g184 : LateRow := ⟨[257,200,142,2176,2117,2060,4096],[2752,768,392,2251,4110,6784,4737,6596,2690,4549,6408,643,2502,4361],3,7,144⟩
def g227 : LateRow := ⟨[256,201,2176,2118,4096],[704,6720,4297,2626,2438,579,6595,6407,4736,6219,4548],3,6,98⟩
def g225 : LateRow := ⟨[256,198,141,2176,2116,2059,4096],[2688,6720,704,2312,2563,4171,4422,4673,6281,6532,516],3,6,110⟩
def g231 : LateRow := ⟨[256,194,138,2112,2056],[6592,576,4608,6530,2561,4420,451,6279,2310,4169],3,5,73⟩
def g267 : LateRow := ⟨[256,200,2176,2117,4096],[2688,4297,6344,704,2438,4485,6532,6219,579,2626,4673,6720],3,6,97⟩
def g217 : LateRow := ⟨[256,200,2176,2118,4096],[2688,6154,4484,578,6720],3,5,71⟩
def g237 : LateRow := ⟨[256,201,2176,2119,4096],[4672,4484,4170,2688,2374,6657,6343,578],3,5,83⟩
def g71 : LateRow := ⟨[256,195,138,81,2112,2055],[6406,705,517,329,2689,2501,2313,4673,2125,4485,4297,6657],3,7,101⟩
def g294 : LateRow := ⟨[129,69,9,2048],[4352,2368,321,4290],2,3,30⟩
def g291 : LateRow := ⟨[192,130,70,9,2049],[2432,448,8,4417,2244],2,4,46⟩
def g308 : LateRow := ⟨[128,67,8,2048],[4352,2242,6,4227,320],2,3,19⟩
def g204 : LateRow := ⟨[192,135,2112,2053],[6528,512,4544,2371,6340,4167],3,4,57⟩
def g206 : LateRow := ⟨[256,198,2176,2116,4096],[6656,640,4672,4358,2625,6594,6154],3,5,58⟩
def g274 : LateRow := ⟨[256,204,2176,2121,4096],[6784,768,455,4612,2377,643,6534,4299,4800,2565,6221,6722,4487,2753,6409],3,7,99⟩
def g218 : LateRow := ⟨[256,201,2176,2119,4096],[2688,578,6720,6280,4547,2374],3,5,73⟩
def g289 : LateRow := ⟨[256,194,133,73,12,2112,2052],[2688,641,2248,75],1,6,50⟩

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61121
open PairBudget Interpolation Packed

def g102 : LateRow := ⟨[128,2048],[2114,256],1,1,4⟩
def g281 : LateRow := ⟨[256,194,135,76,2112,2053],[2560,576,325,6592,6341,2435,2184,4545,4294],3,5,86⟩
def g86 : LateRow := ⟨[256,195,136,2113,2054],[4544,2560,576,4293,2309,325],2,4,55⟩
def g457 : LateRow := ⟨[256,199,2176,2117,4096],[2624,640,6656,4609,2562,6468,515,4421,2374,6280,4233],3,5,68⟩
def g458 : LateRow := ⟨[260,2177,4096],[2499,4609,4421],2,4,13⟩
def g286 : LateRow := ⟨[320,259,201,142,2240,2178,2119,2061,4096],[6784,4800,4361,2565,769,6408,2126,4612,330,2816,4173,6659,2377,581],3,7,186⟩
def g198 : LateRow := ⟨[256,196,136,77,2176,2114,2055,4096],[6592,4608,2624,640,6530,4420,2310],3,5,91⟩
def g509 : LateRow := ⟨[261,2178,4096],[390,2500,2375,4610,4485,4360],2,5,15⟩
def g514 : LateRow := ⟨[128,68,9,2048],[4352,2054,4290,320,69,2305],2,3,24⟩
def g280 : LateRow := ⟨[257,199,141,2176,2117,2059,4096],[2688,704,6720,4422,2124,4673,2375,2626,328,6281,579,6532,4234],3,6,135⟩
def g246 : LateRow := ⟨[256,198,2176,2116,4096],[6592,4608,2624,6467,451,4231],3,4,42⟩
def g323 : LateRow := ⟨[256,198,2176,2117,4096],[640,4672,2625,6154,4421,6657],3,5,49⟩
def g200 : LateRow := ⟨[256,197,138,2176,2115,2056,4096],[2624,640,6656,326,4609,4106,2499,6279],3,5,84⟩
def g427 : LateRow := ⟨[192,130,69,8,2048],[2432,448,134,2244],1,4,28⟩
def g170 : LateRow := ⟨[256,200,144,2176,2117,2061,4096],[6720,2126,769,4486,581,4298,6658,393,4110,2753,6470,2565,6282,2377,4737],3,7,131⟩
def g126 : LateRow := ⟨[256,199,141,2176,2116,2058,4096],[704,2688,4672,6656,642,6531,4359,2626,2187,454,6343,4610,4171,2438],3,6,132⟩
def g389 : LateRow := ⟨[192,131,71,2049],[4352,4290,448,2369],2,3,25⟩
def g319 : LateRow := ⟨[256,198,2176,2116,4096],[6592,576,4608,4294,2561,388,6530],3,4,45⟩
def g78 : LateRow := ⟨[256,194,134,75,2112,2052],[4544,4482,2121,577,2561],2,5,44⟩
def g315 : LateRow := ⟨[256,198,2176,2116,4096],[640,6656,4358,6154,4672,515,6468,2625],3,5,56⟩
def g357 : LateRow := ⟨[192,130,70,11,2048],[576,451,2309,263,75,2560],1,6,48⟩
def g502 : LateRow := ⟨[260,2177,4096],[4672,453,4422,4297,4610,2563,2438],2,5,17⟩
def g488 : LateRow := ⟨[128,68,10,2048],[385,260,135,2370,10,2245,4480,4355],2,5,54⟩
def g340 : LateRow := ⟨[192,133,74,2112,2051],[2432,6464,448,4417],3,3,38⟩
def g363 : LateRow := ⟨[193,137,2112,2055],[6592,576,388,2247,8514,4106,2498,4357,6216,4608,6467],4,5,78⟩
def g344 : LateRow := ⟨[256,195,136,2113,2054],[4544,2560,576,6529,4230],3,4,63⟩
def g44 : LateRow := ⟨[129,68,7,2048],[384,2368],1,3,18⟩
def g512 : LateRow := ⟨[128,69,2048],[4352],2,2,13⟩
def g316 : LateRow := ⟨[256,200,2176,2118,4096],[6656,4672,2311,515,6280,4170,6594,4484,2688],3,5,74⟩
def g333 : LateRow := ⟨[256,194,134,2112,2052],[4480,2496,449],2,3,29⟩
def g331 : LateRow := ⟨[256,199,2176,2117,4096],[6592,4608,2624,6530,4357,514],3,4,53⟩
def g434 : LateRow := ⟨[192,131,70,9,2049],[448,4480,2307,8],2,4,40⟩
def g268 : LateRow := ⟨[256,199,141,2176,2116,2059,4096],[4672,2688,6657,4610,6469,704,2563,4422,6281,516,2375,4234,328,2187],3,6,128⟩
def g330 : LateRow := ⟨[320,258,2176,4096],[6530,640,6405,4232,4672,2499],3,4,17⟩
def g306 : LateRow := ⟨[256,197,139,2176,2115,2057,4096],[2624,577,326,2436,4546,6656,2185,4295,6405],3,5,97⟩
def g517 : LateRow := ⟨[128,71,2048],[4165,4353,2180,2368,195],2,3,18⟩
def g338 : LateRow := ⟨[256,196,137,2176,2114,2055,4096],[4608,2624],2,4,23⟩
def g307 : LateRow := ⟨[256,194,136,2112,2054],[6592,576,6404,388,2247,4106,2498,4357,6216,4608],3,5,73⟩
def g508 : LateRow := ⟨[256,200,2176,2117,4096],[8704,2688,641,8266,4297,6532,2563,6219,8454,4485,6720,516,6407,8642,2438,4673],4,6,89⟩
def g519 : LateRow := ⟨[128,2048],[4228,4416],2,3,11⟩
def g439 : LateRow := ⟨[129,69,2048],[2432,2056,322,134,2307],1,4,14⟩
def g432 : LateRow := ⟨[129,68,2048],[2368,258,2117],1,3,11⟩
def g178 : LateRow := ⟨[129,69,9,2048],[4416,2432,2118,385,71],2,4,43⟩
def g295 : LateRow := ⟨[256,194,137,2112,2055],[576,6592,2498,4357,6216,4608,451,6467,2310,4169],3,5,81⟩
def g175 : LateRow := ⟨[192,133,75,2112,2051],[4544,2121,2560,576,4356,2372,388],2,5,49⟩
def g303 : LateRow := ⟨[193,136,2112,2054],[6528,512,2120,4544,2434,324,6403,4293],3,4,58⟩
def g435 : LateRow := ⟨[128,67,2048],[2054,320,132,2305],1,3,7⟩
def g183 : LateRow := ⟨[192,131,71,12,2049],[512,4544,387,2497,10],2,5,40⟩
def g32 : LateRow := ⟨[130,2048],[2118,2368,259,2243],1,3,10⟩
def g377 : LateRow := ⟨[256,194,138,2112,2056],[6592,4357,2561,6404,4608,2122,326,4169,2373,577],3,5,76⟩
def g326 : LateRow := ⟨[256,199,2176,2117,4096],[4672,452,6154,4421,2688,6657],3,5,56⟩
def g437 : LateRow := ⟨[128,68,8,2048],[8,2181,259,2432],1,4,23⟩
def g403 : LateRow := ⟨[128,67,6,2048],[2304,321],1,3,18⟩
def g317 : LateRow := ⟨[256,201,2176,2119,4096],[4672,4484,4170,2688,2374,6657,6343,578],3,5,75⟩
def g327 : LateRow := ⟨[256,200,2176,2118,4096],[4672,2688,6657,4484,6217,578],3,5,68⟩
def g325 : LateRow := ⟨[256,198,2176,2117,4096],[6656,640,4672,2625,6594,6154,452,4421],3,5,49⟩
def g318 : LateRow := ⟨[320,259,2177,4096],[6720,704,4736,4359,2563,6595,6218],3,5,27⟩
def g516 : LateRow := ⟨[128,70,2048],[320,4165,4353,2180],2,3,18⟩
def g199 : LateRow := ⟨[256,196,137,78,2176,2114,2055,4096],[4608,2624,640,200,6593,4483,2373],3,5,83⟩
def g436 : LateRow := ⟨[128,67,7,2048],[4352,320,6,2242],2,3,27⟩
def g539 : LateRow := ⟨[256,194,134,74,2112,2051],[4480,576,4229,2497],2,4,40⟩
def g396 : LateRow := ⟨[192,131,70,10,2048],[2432,4416,2181,449],2,4,43⟩
def g486 : LateRow := ⟨[131,2048],[2305,2243,196,2181],1,3,8⟩
def g201 : LateRow := ⟨[256,195,136,2113,2054],[6528,4544,2560,2120,6403,4293,576],3,4,68⟩
def g156 : LateRow := ⟨[320,259,200,142,2176,2118,2059,4096],[768,2752,2187,4736,2501,6406,266,4171,6720,580,4485],3,6,147⟩
def g23 : LateRow := ⟨[128,67,7,2048],[2241,4288,256],2,2,18⟩
def g383 : LateRow := ⟨[256,200,2176,2117,4096],[640,6656,4672,6217,4421,2625,4170,2374,578,6531],3,5,74⟩
def g111 : LateRow := ⟨[256,196,138,2176,2114,2056,4096],[704,516,2688,328,2500,4672,2312,4484,2124,4296,4108],2,6,93⟩
def g471 : LateRow := ⟨[192,138,2112,2055],[6592,8514,576,4106,6216,2247,4357,6467,388,2498,4608],4,5,72⟩
def g230 : LateRow := ⟨[256,196,138,2176,2115,2057,4096],[2624,6656,640,4609,6342,2436,4169],3,5,75⟩
def g324 : LateRow := ⟨[256,197,2176,2115,4096],[6592,576,4608,4231,6467,2498],3,4,38⟩
def g394 : LateRow := ⟨[192,130,70,9,2048],[448,2432,4416,323],2,4,49⟩
def g234 : LateRow := ⟨[192,134,2112,2053],[6464,448,4480,2307,6276],3,3,45⟩
def g77 : LateRow := ⟨[256,194,134,75,15,2112,2052],[640,2624,4608,578,2562,201,4546,2185],2,6,78⟩
def g84 : LateRow := ⟨[256,195,135,76,2112,2053],[4545,4168,640,263,2624,2247],2,5,58⟩
def g470 : LateRow := ⟨[256,194,139,2112,2057],[6592,576,2310,4608,6279,8577,2122,4420,8389,451,4232,6530,263,2561],4,5,87⟩
def g468 : LateRow := ⟨[256,194,138,2112,2056],[6592,576,6467,2498,8577,4608,4169,6279,2310,8389,4420,451],4,5,87⟩
def g308 : LateRow := ⟨[256,198,140,2176,2116,2058,4096],[2688,6720,2249,704,6218,4108,4673,2563,453,6532,4422],3,6,105⟩
def g513 : LateRow := ⟨[128,70,2048],[2117,4102,195,2368,4353],2,3,23⟩
def g535 : LateRow := ⟨[256,195,135,76,2112,2052],[4544,640,2624,326,4482,2184],2,5,58⟩
def g533 : LateRow := ⟨[256,195,135,75,2112,2052],[4544,640,4419,2624,2121,326],2,5,65⟩
def g431 : LateRow := ⟨[128,67,6,2048],[256,4288,2115],2,2,23⟩
def g402 : LateRow := ⟨[192,130,69,9,2048],[512,387,73,2496],1,5,34⟩
def g190 : LateRow := ⟨[192,133,2112,2051],[2432,448,2244,4417],2,3,27⟩
def g302 : LateRow := ⟨[193,135,77,2112,2053],[2560,6592,2121,576,4545,2435,325,6404,4294],3,5,77⟩
def g367 : LateRow := ⟨[256,200,2176,2117,4096],[6656,640,2562,4421,6280,4672,6531,515,2374,4233],3,5,76⟩
def g515 : LateRow := ⟨[128,69,2048],[4352,4290,2305,132,320,4165],2,3,21⟩
def g49 : LateRow := ⟨[192,130,70,10,2048],[2180,384,2368,259,4352],2,3,37⟩
def g92 : LateRow := ⟨[256,194,135,76,2112,2053],[576,514,6529,4168,4545,2184,2561],3,5,75⟩
def g368 : LateRow := ⟨[192,131,72,13,2048],[576,2560,4544,2184,514,2435,75,4356,326],2,6,77⟩
def g378 : LateRow := ⟨[256,194,137,2112,2055],[6592,2561,2310,4608,4357,4106,6404,577],3,5,70⟩
def g380 : LateRow := ⟨[256,194,137,2112,2055],[2310,4106,4545,326,6341,2122,2561,4357,577,6592],3,5,74⟩
def g469 : LateRow := ⟨[256,194,139,2112,2057],[576,4608,6279,2310,8389,4420,451,6530,2561,4232,8640],4,5,83⟩
def g523 : LateRow := ⟨[128,66,4,2048],[2240,256],1,2,10⟩
def g521 : LateRow := ⟨[258,196,134,72,10,2114,2052],[2126,16,2314,2502,392,2690,580,267],1,8,41⟩
def g446 : LateRow := ⟨[192,2112],[384,2306,4228],2,2,5⟩
def g345 : LateRow := ⟨[256,194,136,79,2112,2054],[640,4609,2060,4358,6656,6405,578,327,2625,2374],3,6,77⟩
def g193 : LateRow := ⟨[256,194,134,75,2112,2053],[576,4608,2561,4231,451,2121],2,5,49⟩
def g216 : LateRow := ⟨[192,133,75,2112,2051],[2496,6528,4355,512,2245],3,4,50⟩
def g95 : LateRow := ⟨[256,195,136,77,2112,2053],[2561,200,577,6592,4231,4608,2247],3,5,81⟩
def g47 : LateRow := ⟨[129,69,8,2048],[2369,4352,448,197],2,4,32⟩
def g507 : LateRow := ⟨[256,202,2176,2119,4096],[2752,6784,6471,2502,6158,4737,768,4424,455,6659,2690,6346,2377,4612,643,4299],3,7,113⟩
def g273 : LateRow := ⟨[256,198,139,81,2176,2116,2057,4096],[4736,2752,6470,266,705,2125,2564,4423,6282,6721,517,2376,4235,4674],3,7,152⟩
def g536 : LateRow := ⟨[256,195,135,76,2112,2053],[640,2624,4545,2184,389],2,5,60⟩
def g546 : LateRow := ⟨[256,195,135,76,16,2112,2052],[4672,768,454,2689,77,2312,4547],2,7,96⟩
def g440 : LateRow := ⟨[128,67,7,2048],[4352,4164,257,2242,6],2,3,28⟩
def g522 : LateRow := ⟨[65,3],[2240,4],1,2,6⟩
def g444 : LateRow := ⟨[128,68,8,2048],[4352,320,6,2305,4290],2,3,25⟩
def g433 : LateRow := ⟨[128,67,6,2048],[2304,320,4289,6,2179],2,3,20⟩
def g551 : LateRow := ⟨[193,133,72,12,2112,2050],[576,2560,388,4544],2,5,72⟩
def g547 : LateRow := ⟨[256,195,135,76,2112,2052],[4544,640,2184,4419,389,2624],2,5,59⟩
def g379 : LateRow := ⟨[256,194,137,80,2112,2055],[6593,2374,4170,4609,390,6405,2186,2625,4421,202,641],3,6,85⟩
def g459 : LateRow := ⟨[256,194,139,2112,2057],[6592,4608,2122,4169,326,6216,2373,4420,577,6467,2624],3,5,65⟩
def g266 : LateRow := ⟨[256,194,136,79,2112,2054],[2624,640,452,2311,4170,264,2123,6656,4609,6468,2562,4421,6280],3,6,94⟩
def g510 : LateRow := ⟨[256,203,2176,2120,4096],[6784,768,2690,4424,6158,455,4612,6346,643,2377,4800,6534,2565,4299,6722],3,7,105⟩
def g159 : LateRow := ⟨[320,258,200,142,2176,2117,2059,4096],[768,6657,2752,4422,517,2187,4736,6406,2501,4171],3,6,131⟩
def g552 : LateRow := ⟨[193,133,73,12,2112,2050],[576,2560,4544,514],2,5,67⟩
def g390 : LateRow := ⟨[192,132,72,12,2049],[576,10,2560,4544],2,5,40⟩
def g461 : LateRow := ⟨[256,194,138,2112,2056],[326,4545,4357,4169,2561,2373,2185,6592,577,6404],3,5,80⟩
def g291 : LateRow := ⟨[193,136,2112,2054],[6528,512,6340,324,2434,4544,2183,4293],3,4,64⟩
def g311 : LateRow := ⟨[256,194,138,2112,2056],[6592,576,4608,6530,6279,4420,2561,4169,2310,451],3,5,70⟩
def g248 : LateRow := ⟨[129,70,11,2048],[4480,198,2496,10,449,4355,2308],2,5,50⟩
def g231 : LateRow := ⟨[256,197,140,2176,2116,2058,4096],[6656,640,4672,2562,4295,389,6531],3,5,65⟩
def g443 : LateRow := ⟨[128,67,7,2048],[4288,4100,2178,256],2,2,22⟩
def g236 : LateRow := ⟨[193,135,2112,2054],[6528,512,4544,2497,4167,6466],3,4,49⟩
def g417 : LateRow := ⟨[192,130,69,9,2048],[12,262,512,137,387,2122,2372,2247,2497],1,6,32⟩
def g40 : LateRow := ⟨[129,68,6,2048],[2304,320],1,2,13⟩
def g538 : LateRow := ⟨[256,194,134,74,14,2112,2051],[2624,4608,704,12,2562,4357],2,6,58⟩
def g524 : LateRow := ⟨[192,132,72,12,2049],[4480,576,2497,4355,262],2,5,61⟩
def g537 : LateRow := ⟨[192,132,72,12,2049],[576,2560,73,4481],2,5,48⟩
def g398 : LateRow := ⟨[192,131,71,10,2048],[2432,4416,2244,512],2,4,45⟩
def g428 : LateRow := ⟨[128,67,6,2048],[4288,2304,320,69,4226,2179],2,3,29⟩
def g462 : LateRow := ⟨[256,194,139,2112,2056],[4169,4357,4545,2185,2373,2561,389,577,6216,6404,6592],3,5,82⟩
def g125 : LateRow := ⟨[256,198,141,2176,2115,2058,4096],[704,2688,4672,6656,2124,391,6531,4108,2375,642,4359,2626,6343,4610],3,6,114⟩
def g108 : LateRow := ⟨[256,194,137,79,2112,2054],[4672,4610,2250,4422,2062,4234,705,517,2689,329,2501],2,7,74⟩
def g136 : LateRow := ⟨[320,259,201,143,2177,2118,2060,4096],[832,2816,4800,4612,4173,2440,707,268,4424,2691,2252,519],2,7,114⟩
def g203 : LateRow := ⟨[256,197,138,2176,2115,2057,4096],[640,6656,2499,4106,389,4672,6279],3,5,84⟩
def g218 : LateRow := ⟨[192,134,2112,2052],[6464,448,6150,4480,2307],3,3,36⟩
def g548 : LateRow := ⟨[256,194,134,75,16,2112,2051],[2688,4672,2563,2186,768,391,14,4421],2,7,82⟩
def g528 : LateRow := ⟨[256,194,134,74,15,2112,2051],[2624,4608,4294,704,201,2562],2,6,73⟩
def g110 : LateRow := ⟨[256,194,136,78,21,2112,2054],[768,2752,4736,6720,6595,706,518,2690,330,2502,4674,142,2314,4486],3,8,129⟩
def g35 : LateRow := ⟨[192,130,71,2048],[386,2307,448,2432,2119,198],1,4,19⟩
def g39 : LateRow := ⟨[65,3],[130,192,2176],1,2,8⟩
def g101 : LateRow := ⟨[256,198,139,2176,2115,2057,4096],[640,4169,578,2185,6593,4609,2625],3,5,89⟩
def g250 : LateRow := ⟨[192,130,71,2048],[4416,2432,2056,4354,448,2307,4166,260],2,4,28⟩
def g466 : LateRow := ⟨[192,137,2112,2054],[2560,6592,325,6404,2435,8514,4106,4545,576,6216,2247,4357],4,5,73⟩
def g467 : LateRow := ⟨[192,137,2112,2055],[2560,6592,8514,2435,4545,4106,576,6216,2247,4357,6467,388],4,5,75⟩
def g365 : LateRow := ⟨[256,196,139,2113,2057],[4608,263,2122,6530,8389,514,2373,4232,8640,2624,4483,6342],4,5,102⟩
def g169 : LateRow := ⟨[256,200,144,2176,2117,2061,4096],[4736,6720,4674,769,4486,581,4298,393,4110,6658,2753,6470,2565,6282,2377,2189],3,7,137⟩
def g109 : LateRow := ⟨[256,195,137,2113,2055],[2561,2373,2185,4545,4357,4169,640,452,264],2,5,70⟩
def g429 : LateRow := ⟨[192,130,69,8,2048],[2432,448,71,2307],1,4,23⟩
def g474 : LateRow := ⟨[128,67,8,2048],[4164,4352,69,257,2054,2242],2,3,31⟩
def g518 : LateRow := ⟨[128,72,2048],[4417,2432,259,4104,4292],2,4,20⟩
def g441 : LateRow := ⟨[128,67,7,2048],[4288,193,2178,4163],2,2,22⟩
def g322 : LateRow := ⟨[193,137,2112,2055],[4544,8576,8262,6529,2560,4293],4,4,50⟩
def g520 : LateRow := ⟨[128,70,2048],[4102,4416,132],2,3,20⟩
def g335 : LateRow := ⟨[256,194,136,2112,2054],[6464,4480,2496,6402,512],3,3,46⟩
def g393 : LateRow := ⟨[192,131,70,10,2048],[2432,4416,2118,512],2,4,44⟩
def g76 : LateRow := ⟨[192,132,73,13,2112,2050],[576,2560,2183,4544,262],2,5,61⟩
def g346 : LateRow := ⟨[256,194,136,78,2112,2053],[2688,4484,4672,329,517,705,2062,2250,2438,2626,4359],2,7,94⟩
def g460 : LateRow := ⟨[256,194,138,2112,2056],[576,6592,514,4357,2561,2122,6404,326,4608,4169,2373,6216],3,5,81⟩
def g465 : LateRow := ⟨[256,195,140,2112,2057],[6656,640,2186,4672,8641,4484,8453,515,4296,327,4108,6594,2625,6406,2437,6218],4,6,91⟩
def g272 : LateRow := ⟨[256,198,139,81,2176,2115,2057,4096],[6720,4736,6407,705,517,2752,329,2564,2376,4611,2188,4423,6658,4235],3,7,161⟩
def g498 : LateRow := ⟨[192,132,76,2112,2050],[6528,4356,2434,6466,2121,512,4544,199,4231,2309,6341,387],3,5,57⟩
def g310 : LateRow := ⟨[193,137,2112,2054],[6528,512,4544,6403,2434,4293,6152,324,2183],3,4,65⟩
def g511 : LateRow := ⟨[256,195,140,2112,2057],[4421,2625,6405,4609,2124,6593,328,4108,2312,516,4296,2500,6280,704],3,6,88⟩
def g91 : LateRow := ⟨[256,194,135,76,2112,2053],[2560,576,2498,514,4168,6529,2184,4545,200],3,5,85⟩
def g506 : LateRow := ⟨[256,201,2176,2118,4096],[2752,392,2314,4549,4236,580,6784,6471,6158,2502,4737,4424,768,6659,6346,2690],3,7,99⟩
def g270 : LateRow := ⟨[256,194,135,77,19,2112,2053],[4672,2688,2124,6406,704,516,2563,328,4610,2375,140,6657,4422],3,7,124⟩

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61121
