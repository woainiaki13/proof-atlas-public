import SeparatedGMM.MachineGridBankInputs

/-! Phase-level dyadic training. The same raw training packet is presented to
every scale. The fresh-panel graph receives all learned coefficient arrays
and its arithmetic threshold table in the exact representation it consumes. -/
namespace SeparatedGMM.MachineGridTraining
open Machine MachineInput MachineCompiler MachineSigns MachineGroupGraph TensorPhysicalArray
open MachineTensorNetwork MachinePairStats PhysicalSplit MachineAffineTranspose

structure Stored {d X T} {M : Model d X} (L : Layout M T) (Y : Fin T→Point d) (s : State) : Prop where
  panel : ∀ i : Fin T,reads s (L.panel+i.val*d) (rotated M.rotation (Y i))
  centers : MachineMask.centersAt s L.centers M.mask.c
  radii : reads s L.radii (TensorPhysicalArray.radii M.mask)
  limit : s.reals L.limit=pairLimit M.mask
  norm : s.reals L.norm=PhysicalEdge.normCut M.mask.b d M.n

structure Geometry {d X T} {M : Model d X} (L : Layout M T) : Prop where
  panel : L.panel+T*d≤L.thresholds
  centers : L.centers+M.H*M.m≤L.thresholds
  radii : L.radii+M.H≤L.thresholds
  limit : L.limit<L.thresholds
  norm : L.norm<L.thresholds
  tables : L.thresholds+(M.J+1)+(M.J+1)≤L.coeffs

theorem Stored.carry {p X T s t} {M : Model p X} {L : Layout M T} {Y : Fin T→Point p}
    (v : Stored L Y s) (g : Geometry L) (f : ∀ j,30≤j → j<L.thresholds → t.reals j=s.reals j) : Stored L Y t := by
  refine ⟨?_,?_,?_,(f _ L.limLo g.limit).trans v.limit,(f _ L.normLo g.norm).trans v.norm⟩
  · intro i j
    have e := MachineTapeLayout.indexBound i j
    exact (f _ (by have := L.panelLo; omega) (by have := g.panel; omega)).trans (v.panel i j)
  · intro i j
    have e := MachineTapeLayout.indexBound i j
    exact (f _ (by have := L.cenLo; omega) (by have := g.centers; omega)).trans (v.centers i j)
  · intro i
    exact (f _ (by have := L.radLo; omega) (by have := g.radii; have := i.isLt; omega)).trans (v.radii i)

def code (train : Stmt) := Stmt.seq MachineGridBankInputs.code (MachineGridBankLoop.code train)
def cost (n G V C : ℕ) := MachineGridBankInputs.cost n G+MachineGridBankLoop.cost G V C
abbrev preserved (z : ℕ) := z<7 ∨ z=379 ∨ (1024≤z ∧ z<1250) ∨ 2008<z

structure Frame (s t : State) (bound : ℕ) : Prop extends Streams s t where
  ints : ∀ j,preserved j → t.ints j=s.ints j
  prefix_ : ∀ j,30≤j → j<bound → t.reals j=s.reals j

/-- The single-scale execution certificate is instantiated with the recursive
arithmetic trainer. Its semantics explicitly name the one shared raw tape. -/
theorem execute {d obs p X T} (xs : List Bool) (tape : Tape d obs) (s : State) (M : Model p X) (L : Layout M T)
    (Y : Fin T→Point p) (reg : Registers L s) (facts : Stored L Y s) (geo : Geometry L)
    (src : 30≤s.ints 1083) (before : s.ints 1083<L.thresholds) (bp : realReg s 1083=M.base)
    (train : Stmt) (C : ℕ) (E : State→Prop) (stable : MachineGridBankLoop.Stable E)
    (ready : ∀ a,MachineGridBankInputs.Frame s a L.thresholds (M.J+1) →
      (∀ i : Fin (M.J+1),a.reals (L.thresholds+(M.J+1)+i)=(PhysicalEdge.grid M.base i)⁻¹) → E a)
    (single : MachineGridBankLoop.Single (xs:=xs) tape M E train C L.coeffs (L.thresholds+(M.J+1))) :
    ∃ t c, Executes xs tape (code train) s t c ∧ c≤cost M.n (M.J+1) M.stride C ∧ Registers L t ∧ Bank L Y t ∧
      Frame s t L.thresholds := by
  obtain ⟨a,ha,setup,cut,inv,fa⟩ := MachineGridBankInputs.execute xs tape s M L reg src before bp
  obtain ⟨t,c,ht,cap,_,mat,fr⟩ := MachineGridBankLoop.execute xs tape M E stable train C _ _ L.coeffLo single a setup
    (ready a fa inv)
  have safe := geo.tables
  have ints (j : ℕ) (hj : preserved j) : t.ints j=s.ints j :=
    (fr.regs _ (by unfold preserved MachineGridBankLoop.fixed MachineGridBankLoop.outside at *; omega)).trans
      (fa.regs _ (by unfold preserved MachineGridBankInputs.stableInt at *; omega))
  have earlier (j : ℕ) (jl : 30≤j) (jh : j<L.thresholds) := (fr.prefix_ j jl (by omega)).trans (fa.mem j jl (Or.inl jh))
  have bk := facts.carry geo earlier
  refine ⟨t,_,ha.seq ht,Nat.add_le_add_left cap _,reg.transfer (fun j hj=>ints j (by unfold preserved; omega)),
    ⟨bk.panel,bk.centers,bk.radii,bk.limit,bk.norm,?_,mat⟩,
    ⟨⟨fr.samples.trans fa.samples,fr.coins.trans fa.coins,fr.output.trans fa.output,fr.inputPos.trans fa.inputPos⟩,
      ints,earlier⟩⟩
  intro i
  exact (fr.prefix_ _ (by have := L.thLo; omega) (by have := i.isLt; omega)).trans (cut i)

open MachineSchedule
def costExpr {v} (n G V C : Expr v) : Expr v :=
  let a := @Expr.plus v
  let m := @Expr.times v
  let c := @Expr.nat v
  let tables := a (a (a (m (c 64) n) (m (c 48) G)) (c 280)) (a (m (c 48) G) (c 64))
  a (a (c 32) (a (a (m (c 32) G) (c 16)) (a (c 40) tables))) (a (m (a (a C (m (c 32) V)) (c 56)) G) (c 40))

theorem costEval {v} (x : Fin v→ℕ) (n G V C : Expr v) :
    (costExpr n G V C).eval x=cost (n.eval x) (G.eval x) (V.eval x) (C.eval x) := rfl

theorem polynomial : ∃ B e : ℕ, ∀ Z (x : Fin 4→ℕ), 1≤Z → (∀ i,x i≤Z) →
    cost (x 0) (x 1) (x 2) (x 3)≤B*Z^e := polynomialBound (costExpr (.var 0) (.var 1) (.var 2) (.var 3))

end SeparatedGMM.MachineGridTraining
