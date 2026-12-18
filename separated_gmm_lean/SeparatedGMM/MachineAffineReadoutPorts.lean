import SeparatedGMM.MachineAffineReadoutMean
import SeparatedGMM.MachineAffineReadoutLift
import SeparatedGMM.MachineAffineGram
import SeparatedGMM.MachineAffineTranspose

/-! Input arrays and two output tables of the low-dimensional center reader. -/
namespace SeparatedGMM.MachineAffineReadout
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec)

structure Layout (k d p m : ℕ) where
  points : ℕ
  masks : ℕ
  origin : ℕ
  basis : ℕ
  transposed : ℕ
  means : ℕ
  result : ℕ
  pointsLo : 32≤points
  masksLo : 32≤masks
  originLo : 32≤origin
  basisLo : 32≤basis
  pointsEnd : points+(m-1)*p+p≤transposed
  masksEnd : masks+k*m≤transposed
  originEnd : origin+d≤transposed
  basisEnd : basis+p*d≤transposed
  transposedEnd : transposed+p*m≤means
  meansEnd : means+k*p≤result

structure Registers {k d p m} (L : Layout k d p m) (s : State) : Prop where
  rows : s.ints 450=k
  size : s.ints 451=m
  width : s.ints 452=p
  dim : s.ints 453=d
  points : s.ints 454=L.points
  masks : s.ints 455=L.masks
  origin : s.ints 456=L.origin
  basis : s.ints 457=L.basis
  transposed : s.ints 458=L.transposed
  means : s.ints 459=L.means
  result : s.ints 460=L.result

theorem Registers.transfer {k d p m} {L : Layout k d p m} {s t : State} (h : Registers L s)
    (hi : ∀ j,450≤j → j≤460 → t.ints j=s.ints j) : Registers L t := by
  cases h
  constructor <;> (rw [hi _ (by decide) (by decide)]; assumption)

def outside (b n j : ℕ) := j<b ∨ b+n≤j

structure Protected {k d p m} (s t : State) (L : Layout k d p m) (r : ℕ) : Prop where
  mem : ∀ j, 30≤j → outside L.means (r*p) j → outside L.result (r*d) j → t.reals j=s.reals j
  regs : ∀ j, j<463 → t.ints j=s.ints j
  io : Streams s t

def advance := Stmt.seq (MachineNatural.add 463 451 467) (.seq (MachineNatural.add 464 452 467)
  (MachineNatural.add 465 453 467))

theorem advanceExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape advance s t (32*s.ints 451+32*s.ints 452+32*s.ints 453+48) ∧
      t.ints 463=s.ints 463+s.ints 451 ∧ t.ints 464=s.ints 464+s.ints 452 ∧
      t.ints 465=s.ints 465+s.ints 453 ∧
      (∀ j,j≠463 → j≠464 → j≠465 → j≠467 → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  obtain ⟨a,ha,ap,ai,ad⟩ := MachineNatural.addExec xs tape 463 451 467 s (by decide)
  obtain ⟨b,hb,bp,bi,bd⟩ := MachineNatural.addExec xs tape 464 452 467 a (by decide)
  obtain ⟨t,ht,tp,ti,td⟩ := MachineNatural.addExec xs tape 465 453 467 b (by decide)
  have a452 := ai 452 (by decide) (by decide)
  have b453 := (bi 453 (by decide) (by decide)).trans (ai 453 (by decide) (by decide))
  refine ⟨t,?_,(ti _ (by decide) (by decide)).trans ((bi _ (by decide) (by decide)).trans ap),?_,?_,
    fun j j1 j2 j3 j4=>(ti j j4 j3).trans ((bi j j4 j2).trans (ai j j4 j1)),
    ⟨td.1.trans (bd.1.trans ad.1),td.2.1.trans (bd.2.1.trans ad.2.1),
      td.2.2.1.trans (bd.2.2.1.trans ad.2.2.1),td.2.2.2.1.trans (bd.2.2.2.1.trans ad.2.2.2.1),
      td.2.2.2.2.trans (bd.2.2.2.2.trans ad.2.2.2.2)⟩⟩
  · convert ha.seq (hb.seq ht) using 1; rw [a452,b453]; omega
  · rw [ti _ (by decide) (by decide),bp,ai _ (by decide) (by decide),a452]
  · rw [tp,b453,bi _ (by decide) (by decide),ai _ (by decide) (by decide)]

end SeparatedGMM.MachineAffineReadout
