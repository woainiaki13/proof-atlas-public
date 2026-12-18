import SeparatedGMM.MachineAnnulusRecord
import Mathlib.Logic.Equiv.Fin.Basic

/-! Row-major threshold/root indices and the layout of the three candidate arrays. -/
namespace SeparatedGMM.MachineAnnulusTable
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns

def count (m : ℕ) := m*m*m
def encode {p q} (i : Fin p) (j : Fin q) := finProdFinEquiv (i,j)
theorem value {p q} (i : Fin p) (j : Fin q) : (encode i j).val=i.val*q+j.val := by
  change j.val+q*i.val=_; ac_rfl

noncomputable def radius {m E} [PseudoMetricSpace E] (X : Fin m → E) (h : Fin (m*m)) :=
  dist (X (finProdFinEquiv.symm h).1) (X (finProdFinEquiv.symm h).2)
noncomputable def table {m E} [PseudoMetricSpace E] (X : Fin m → E) (k : Fin (count m)) :=
  LowInitializer.node X (radius X (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem encoded {m E} [PseudoMetricSpace E] (X : Fin m → E) (h : Fin (m*m)) (x : Fin m) :
    table X (encode h x)=LowInitializer.node X (radius X h) x := by simp [table,encode]

theorem coverage {m E} [PseudoMetricSpace E] (X : Fin m → E) (U : Finset (Fin m)) :
    U∈LowInitializer.nodes X ↔ ∃ i,table X i=U := by
  rw [LowInitializer.memNodes]
  constructor
  · rintro ⟨a,b,x,rfl⟩; exact ⟨encode (encode a b) x,by rw [encoded]; simp [radius,encode]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,_,rfl⟩

structure Layout (m : ℕ) where
  mat : ℕ
  old : ℕ
  dest : ℕ
  factor : ℕ
  masks : ℕ
  cards : ℕ
  flags : ℕ
  matLow : 8≤mat
  oldMat : mat+m*m≤old
  destMat : mat+m*m≤dest
  apart : old+m≤dest ∨ dest+m≤old
  factorLow : 8≤factor
  factorOld : factor<old
  factorDest : factor<dest
  oldOut : old+m≤masks
  destOut : dest+m≤masks
  masksOut : masks+count m*m≤cards
  cardsOut : cards+count m≤flags

def Layout.addresses {m} (L : Layout m) (h : Fin (m*m)) : Addresses m :=
  ⟨L.mat,L.old,L.dest,L.mat+h,L.matLow,L.matLow.trans (Nat.le_add_right ..),L.oldMat,L.destMat,
    by have := L.oldMat; have := h.isLt; omega,by have := L.destMat; have := h.isLt; omega,L.apart⟩

def shield {m} (L : Layout m) (z : ℕ) := 8≤z ∧ (z<L.old ∨ L.old+m≤z) ∧ (z<L.dest ∨ L.dest+m≤z)
def outside (base len z : ℕ) := z<base ∨ base+len≤z

structure Inputs {m E} [PseudoMetricSpace E] (L : Layout m) (X : Fin m → E) (w : ℕ) (s : State) : Prop where
  count : s.ints 407=m
  mat : s.ints 408=L.mat
  old : s.ints 405=L.old
  dest : s.ints 406=L.dest
  factor : s.ints 383=L.factor
  values : ∀ i j : Fin m, s.reals (L.mat+i.val*m+j)=dist (X i) (X j)
  scale : s.reals L.factor=3*(w:ℝ)

structure Status {m E} [PseudoMetricSpace E] (L : Layout m) (X : Fin m → E) (w : ℕ) (s t : State) (i : ℕ) : Prop
    extends MachineAnnulusScan.IO s t where
  data_ : Inputs L X w t
  masks : t.ints 401=L.masks+i*m
  cards : t.ints 402=L.cards+i
  flags : t.ints 403=L.flags+i
  computed : ∀ k : Fin (count m), k.val < i →
    (∀ j : Fin m, t.reals (L.masks+k.val*m+j)=mask (table X k) j) ∧
    t.reals (L.cards+k)=(table X k).card ∧
    t.reals (L.flags+k)=(if LowInitializer.passes X w (table X k) then 1 else 0)
  memory : ∀ z, shield L z → outside L.masks (i*m) z → outside L.cards i z → outside L.flags i z →
    t.reals z=s.reals z
  regs : ∀ j, j<340 ∨ 415<j → t.ints j=s.ints j

theorem Status.start {m E} [PseudoMetricSpace E] {L : Layout m} {X : Fin m → E} {w : ℕ} {s : State}
    (h : Inputs L X w s) (maskPtr : s.ints 401=L.masks) (card : s.ints 402=L.cards) (pass : s.ints 403=L.flags) :
    Status L X w s s 0 := ⟨⟨rfl,rfl,rfl,rfl⟩,h,by simpa,by simpa,by simpa,fun _ hi=>by omega,
      fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩

theorem Status.rebase {m E} [PseudoMetricSpace E] {L : Layout m} {X : Fin m → E} {w i : ℕ} {s t u : State}
    (st : Status L X w s t i) (regs : ∀ j, j<340 ∨ 415<j ∨ j∈([401,402,403,407,408,405,406,383]:List ℕ) →
      u.ints j=t.ints j) (reals : u.reals=t.reals) (io : MachineAnnulusScan.IO t u) : Status L X w s u i := by
  have h := st.data_
  refine ⟨st.toIO.trans io,⟨(regs _ (by decide)).trans h.count,(regs _ (by decide)).trans h.mat,
    (regs _ (by decide)).trans h.old,(regs _ (by decide)).trans h.dest,(regs _ (by decide)).trans h.factor,
    by rw [reals]; exact h.values,by rw [reals]; exact h.scale⟩,
    (regs _ (by decide)).trans st.masks,(regs _ (by decide)).trans st.cards,(regs _ (by decide)).trans st.flags,
    by rw [reals]; exact st.computed,by rw [reals]; exact st.memory,fun j hj=>(regs j (by tauto)).trans (st.regs j hj)⟩

end SeparatedGMM.MachineAnnulusTable
