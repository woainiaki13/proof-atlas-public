import SeparatedGMM.MachineAffineFresh
import SeparatedGMM.MachineAffineProjectBatch
import SeparatedGMM.MachineAffineDistance

/-! A single physical input stage for both clustering branches: collect fresh unmarked
observations, project them through the fitted plane and write their distance matrix. -/
namespace SeparatedGMM.MachineAffinePanel
open Machine MachineCompiler MachineInput MachineSchedule MachineGaussianBatch
open MachineAffinePower (inVec apart)
open MachineAffineThin MachineAffineFresh MachineAffineBatch MachineAffineSchedule MachineAffineSpatial

def projectPorts : List Assignment := [.copy 277 201,.copy 278 206,.copy 279 200,.copy 280 202,
  .copy 281 0,.copy 282 205,.copy 283 203]
def distancePorts : List Assignment := [.copy 280 203,.copy 281 206,.copy 282 205,.copy 283 204]

def code (q m : Expr 5) := Stmt.seq (MachineAffineFresh.code q m) (.seq (assignments projectPorts)
  (.seq MachineAffineProjectBatch.code (.seq (assignments distancePorts) MachineAffineDistance.code)))
def cost (q m : Expr 5) := Expr.plus (MachineAffineFresh.cost q m) (.plus (.nat 56)
  (.plus (MachineAffineProjectBatch.costExpr (.var 0) q m) (.plus (.nat 32) (MachineAffineDistance.costExpr q m))))

structure Panel {d p m : ℕ} (t : State) (k N : ℕ) (P : AffineFit.Plane d p) (X : AffineFit.Draws d m) : Prop where
  plane : ReferenceOut (k:=k) t N P
  projected : ∀ i : Fin m, inVec t (projectedBase d k N m+i.val*p) (AffineFit.project P.2 P.1 (X i))
  distances : ∀ i j : Fin m,t.reals (distanceBase d k N m p+i.val*m+j)=
    Parameters.dist₂ (AffineFit.project P.2 P.1 (X i)) (AffineFit.project P.2 P.1 (X j))

private theorem layoutOK (d k N p : ℕ) (h : p≤k) :
    9≤means d k N ∧ means d k N+d≤basis d k N ∧
      basis d k N+p*d≤rawBase d k N := by
  refine ⟨by dsimp [means,transposed,base]; omega,?_,?_⟩
  · dsimp [basis,powered,work,source,cov]; omega
  · unfold rawBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right d h) _

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (q m : Expr 5) (x : Fin 5 → ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (cap : s.samples+m.eval x≤n)
    (small : q.eval x≤x 1) (P : AffineFit.Plane d (q.eval x))
    (ref : ReferenceOut (k:=x 1) s (batchCount.eval x) P) :
    let N := batchCount.eval x
    let k := x 1
    let M := m.eval x
    let p := q.eval x
    ∃ t, Executes xs tape (code q m) s t ((cost q m).eval x) ∧
      Panel t k N P (rows tape s.samples M cap) ∧ Stored t d k N M p ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.samples=s.samples+M ∧ t.coins=s.coins ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N k M p
  let X := rows tape s.samples M cap
  obtain ⟨a,ha,f,raw,mem,ai,as_,ac,ao,ap⟩ := MachineAffineFresh.run xs tape s q m x rd regs cap
  change ∀ j, j<rawBase d k N ∨ projectedBase d k N M≤j → a.reals j=s.reals j at mem
  obtain ⟨ol,ob,br⟩ := layoutOK d k N p small
  have rawLo : 9≤rawBase d k N := by omega
  have projLo : 9≤projectedBase d k N M := by unfold projectedBase; omega
  have distLo : 9≤distanceBase d k N M p := by unfold distanceBase; omega
  let L : MachineAffineProjectBatch.Layout d p M := ⟨rawBase d k N,means d k N,basis d k N,projectedBase d k N M,
    rawLo,ol,by omega,projLo,Or.inl le_rfl,Or.inl (by dsimp [projectedBase]; omega),Or.inl (by dsimp [projectedBase]; omega)⟩
  let u := assigned a projectPorts
  have ptr : MachineAffineProjectBatch.Registers L u := ⟨f.basis_,f.rank,f.origin,f.raw,(ai 0).trans rd,f.count,f.projected⟩
  have basisVals (i : Fin p) : inVec u (L.basis+i.val*d) (P.2 i) := by
    intro j
    have edge := Nat.mul_le_mul_right d i.isLt
    rw [Nat.succ_mul] at edge
    exact (mem (basis d k N+i.val*d+j.val) (Or.inl (by have := j.isLt; omega))).trans (ref.basis_ i j)
  have originVals : inVec u L.origin P.1 := fun j => (mem (means d k N+j.val) (Or.inl (by have := j.isLt; omega))).trans (ref.origin j)
  obtain ⟨b,hb,vecs,g⟩ := MachineAffineProjectBatch.batchExec xs tape u X P.2 P.1 L raw basisVals originVals ptr
  have pre (j : ℕ) (hj : j<277) : b.ints j=a.ints j := by
    rw [g.regs j (by omega)]
    have ne (i : ℕ) (h : 277 ≤ i) : j≠i := by omega
    simp [u,projectPorts,assigned,Assignment.act,setI,write,ne]
  let c := assigned b distancePorts
  have sr : c.ints 280=projectedBase d k N M := (pre _ (by decide)).trans f.projected
  have sz : c.ints 282=M := (pre _ (by decide)).trans f.count
  have wd : c.ints 281=p := (pre _ (by decide)).trans f.rank
  have ds : c.ints 283=distanceBase d k N M p := (pre _ (by decide)).trans f.distances
  let Y (i : Fin M) := AffineFit.project P.2 P.1 (X i)
  obtain ⟨t,ht,dist,fr⟩ := MachineAffineDistance.matrixExec xs tape c Y _ _ projLo distLo
    (Or.inl le_rfl) vecs sr wd sz ds
  have reg (j : ℕ) (hj : j<277) : t.ints j=a.ints j := by
    rw [fr.regs j (by omega)]
    have ne (i : ℕ) (h : 280 ≤ i) : j≠i := by omega
    simpa [c,distancePorts,assigned,Assignment.act,setI,write,ne] using pre j hj
  have prefix_ (j : ℕ) (hj : 9≤j) (before : j<rawBase d k N) : t.reals j=s.reals j :=
    (fr.mem j hj (Or.inl (by dsimp [distanceBase,projectedBase]; omega))).trans
      ((g.mem j hj (Or.inl (by change j<projectedBase d k N M; unfold projectedBase; omega))).trans (mem j (Or.inl before)))
  refine ⟨t,?_,⟨⟨fun j=>(prefix_ _ (by omega) (by have := j.isLt; omega)).trans (ref.origin j),?_⟩,?_,dist⟩,
    ⟨(reg _ (by decide)).trans f.origin,(reg _ (by decide)).trans f.basis_,(reg _ (by decide)).trans f.raw,
    (reg _ (by decide)).trans f.projected,(reg _ (by decide)).trans f.distances,(reg _ (by decide)).trans f.count,
    (reg _ (by decide)).trans f.rank⟩,fun j=>(reg _ (by omega)).trans (ai j),
    fr.io.samples.trans (g.io.samples.trans as_),fr.io.coins.trans (g.io.coins.trans ac),
    fr.io.output.trans (g.io.output.trans ao),fr.io.inputPos.trans (g.io.inputPos.trans ap)⟩
  · convert ha.seq ((assignmentsExec xs tape projectPorts a).seq (hb.seq ((assignmentsExec xs tape distancePorts b).seq ht))) using 1
    simp only [cost,Expr.eval,MachineAffineProjectBatch.costExprEval,MachineAffineDistance.costExprEval,rd]; rfl
  · intro i j
    have edge := Nat.mul_le_mul_right d i.isLt
    rw [Nat.succ_mul] at edge
    change i.val*d+d≤p*d at edge
    exact (prefix_ (basis d k N+i.val*d+j.val) (by omega) (by have := j.isLt; omega)).trans (ref.basis_ i j)
  · intro i j
    have edge := Nat.mul_le_mul_right p i.isLt
    rw [Nat.succ_mul] at edge
    have jlt : j.val<p := j.isLt
    exact (fr.mem (projectedBase d k N M+i.val*p+j.val) (by omega) (Or.inl (by dsimp [distanceBase]; omega))).trans (vecs i j)
end SeparatedGMM.MachineAffinePanel
