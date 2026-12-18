import SeparatedGMM.MachineGridBankLoop

/-! Connect the phase's positive guarded base and the graph ABI to both
dyadic tables. The pointer to the inverse table is obtained by adding the
public grid length to the cutoff-table base. -/
namespace SeparatedGMM.MachineGridBankInputs
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineGroupGraph MachineGridBankLoop
open MachineAffineTranspose (Streams)
def start : List Assignment := [.copy 2000 1213,.copy 2001 1216,.copy 2002 1217,.copy 2003 1218]
def wire : List Assignment := [.copy 16 2001,.copy 17 1083,.copy 18 2002,.copy 39 1216,.copy 46 1211]
def code := Stmt.seq (assignments start) (.seq (MachineNatural.add 2001 2002 1999)
  (.seq (assignments wire) MachineGridScales.code))
def cost (n G : ℕ) := 32+((32*G+16)+(40+MachineGridScales.cost n G))
abbrev stableInt (j : ℕ) := j<7 ∨ 100≤j ∧ (j<1999 ∨ 2003<j)

structure Frame (s t : State) (T G : ℕ) : Prop extends Streams s t where
  regs : ∀ j,stableInt j → t.ints j=s.ints j
  mem : ∀ z,30≤z → (z<T ∨ T+G+G≤z) → t.reals z=s.reals z

theorem execute {d obs p X T} (xs : List Bool) (tape : Tape d obs) (s : State) (M : Model p X) (L : Layout M T)
    (reg : Registers L s) (src : 30≤s.ints 1083) (before : s.ints 1083<L.thresholds) (bp : realReg s 1083=M.base) :
    let G := M.J+1
    let I := L.thresholds+G
    ∃ t, Executes xs tape code s t (cost M.n G) ∧ Setup M L.coeffs I t ∧
      (∀ j : Fin G,t.reals (L.thresholds+j)=MachineGridTest.cutoff M.n (PhysicalEdge.grid M.base j)) ∧
      (∀ j : Fin G,t.reals (I+j)=(PhysicalEdge.grid M.base j)⁻¹) ∧ Frame s t L.thresholds G := by
  intro G I
  let a := assigned s start
  obtain ⟨b,hb,inv,bi,bd⟩ := MachineNatural.addExec xs tape 2001 2002 1999 a (by decide)
  have ag : a.ints 2002=G := reg.length
  have at_ : a.ints 2001=L.thresholds := reg.grid
  rw [ag] at hb
  rw [ag,at_] at inv
  let u := assigned b wire
  have basePtr : u.ints 17=s.ints 1083 := bi 1083 (by decide) (by decide)
  have baseValue : realReg u 17=M.base := by
    unfold realReg; rw [basePtr]; exact (congrFun bd.1 _).trans bp
  have scount : u.ints 18=G := (bi 2002 (by decide) (by decide)).trans ag
  have th : u.ints 39=L.thresholds := (bi 1216 (by decide) (by decide)).trans reg.grid
  have dep : u.ints 46=M.n := (bi 1211 (by decide) (by decide)).trans reg.depth
  obtain ⟨t,ht,cut,iv,mem,ti,ss,co,out,ip⟩ := MachineGridScales.execute xs tape u I L.thresholds M.base baseValue
    (basePtr ▸ src) M.pos (basePtr ▸ before) inv th L.thLo le_rfl dep scount
  have fixed_ (j : ℕ) (h : 100≤j) : t.ints j=b.ints j := by
    rw [ti j (Or.inr h)]
    have ne (r : ℕ) (q : r<100) : j≠r := by omega
    simp (disch:=omega) [u,wire,assigned,Assignment.act,setI,write,ne]
  refine ⟨t,(assignmentsExec xs tape start s).seq (hb.seq ((assignmentsExec xs tape wire b).seq ht)),
    ⟨(fixed_ 2000 (by decide)).trans ((bi 2000 (by decide) (by decide)).trans reg.coeff),
      (fixed_ 2001 (by decide)).trans inv,(fixed_ 2002 (by decide)).trans ((bi 2002 (by decide) (by decide)).trans ag),
      (fixed_ 2003 (by decide)).trans ((bi 2003 (by decide) (by decide)).trans reg.stride)⟩,
    cut,iv,⟨⟨ss.trans bd.2.2.1,co.trans bd.2.2.2.1,out.trans bd.2.2.2.2,ip.trans bd.2.1⟩,?_,?_⟩⟩
  · intro j hj
    have ne (r : ℕ) (q : 1999≤r) (v : r≤2003) : j≠r := by unfold stableInt at hj; omega
    have w : u.ints j=b.ints j := by
      have nn (r : ℕ) (q : 16≤r) (v : r≤46) : j≠r := by unfold stableInt at hj; omega
      simp (disch:=omega) [u,wire,assigned,Assignment.act,setI,write,nn]
    rw [ti j (by unfold stableInt at hj; omega),w,bi j (ne 1999 (by decide) (by decide)) (ne 2001 (by decide) (by decide))]
    simp (disch:=omega) [a,start,assigned,Assignment.act,setI,write,ne]
  · intro z zl safe
    exact (mem z zl (by omega) (by dsimp [I]; omega)).trans (congrFun bd.1 _)

end SeparatedGMM.MachineGridBankInputs
