import SeparatedGMM.MachineAffineGlobalFitObserved

/-! Numerical thin-plane fit in the global workspace, directly from the
shared cached Gaussian sketch and the covariance of the cached fit samples. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec apart)
open MachineAffinePowerBatch (outside)

def sketchPorts : List Assignment :=
  [.copy 291 186,.copy 286 190,.copy 289 1024,.copy 290 0,.copy 287 1024]
def fitPorts : List Assignment := [.copy 239 189,.copy 240 0,.copy 224 190,.copy 225 192,.copy 226 191,
  .copy 227 196,.copy 228 1024,.copy 223 193]
def numerical := Stmt.seq (assignments sketchPorts) (.seq transpose (.seq (assignments fitPorts) MachineAffinePowerFit.code))
def numericalCost (d p m : ℕ) := 40+(((56+32*p)*d+56)*p+8+(64+MachineAffinePowerFit.cap d p m))

theorem numericalExec {d n p N} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout d p N)
    (scale R : ℕ) (hd : 0<d) (hp : p≤d) (X : AffineFit.Draws d N) (G : AffineFit.Seed d p)
    (P : Ports L s (AffineFit.steps d R (AffineFit.tolerance scale))) (dim : s.ints 0=d)
    (seed : ∀ i : Fin d,∀ j : Fin p,s.reals (L.seed+i.val*p+j)=G i j)
    (origin : inVec s L.origin (AffineFit.origin X)) (cov : MachineAffinePower.inMatrix s L.cov (AffineFit.covariance X)) :
    ∃ t c, Executes xs tape numerical s t c ∧ c≤numericalCost d p (AffineFit.steps d R (AffineFit.tolerance scale)) ∧
      inVec t L.origin (AffineFit.origin X) ∧ (∀ i : Fin p,inVec t (L.basis+i.val*d) (AffineFit.fit hp scale R X G i)) ∧
      (∀ j,10<j → j<L.heap → t.reals j=s.reals j) ∧ Streams s t := by
  have ml := L.rawLo
  have ge := L.rawEnd
  have ae := L.seedEnd
  have he := L.heapEnd
  have te := L.tranEnd
  have oe := L.originEnd
  have ce := L.covEnd
  have xe := L.srcEnd
  have we := L.tempEnd
  have pe := L.poweredEnd
  let A : MachineAffinePowerBatch.Geometry d p := ⟨L.cov,L.src,L.temp,L.powered,by omega,by omega,by omega,
    by omega,Or.inl ce,Or.inl (by omega),Or.inl (by omega),Or.inl xe,Or.inl (by omega),Or.inl we⟩
  let a := assigned s sketchPorts
  have sr : a.ints 291=L.seed := P.seed
  have dt : a.ints 286=L.src := P.src
  have ct : a.ints 289=p := P.width
  have dd : a.ints 290=d := dim
  have st : a.ints 287=p := P.width
  have strip : (d-1)*p+p=d*p := by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
  obtain ⟨b,eb,vals,mem,_,bi,bs⟩ := transposeExec xs tape d p p a ct dd st (by rw [sr,dt,Nat.add_assoc,strip]; omega)
  let u := assigned b fitPorts
  have fixed (j : ℕ) (hj : j<284 ∨ 291<j) : b.ints j=s.ints j := by
    rw [bi j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ne (r : ℕ) (lo : 286≤r) (hi : r≤291) : j≠r := by omega
    simp [a,sketchPorts,assigned,Assignment.act,setI,write,ne]
  have gg (j : Fin p) : inVec u (L.src+j.val*d) ((Matrix.of G).col j) := by
    intro i
    change b.reals _=_
    rw [←dt,vals,sr]; exact seed i j
  have matrix : MachineAffinePower.inMatrix u A.matrix (AffineFit.covariance X) := by
    intro i j
    have ij := MachineTapeLayout.indexBound i j
    exact (mem _ (Or.inl (by rw [dt]; dsimp [A]; omega))).trans (cov i j)
  obtain ⟨t,c,run,cap,rows,tm,ts,tc,to_⟩ := MachineAffinePowerFit.fitExec xs tape u hp scale R X G A L.basis
    (by omega) (Or.inl pe) matrix gg ((fixed 189 (by decide)).trans P.cov) ((fixed 0 (by decide)).trans dim)
    ((fixed 190 (by decide)).trans P.src) ((fixed 192 (by decide)).trans P.powered) ((fixed 191 (by decide)).trans P.temp)
    ((fixed 196 (by decide)).trans P.steps) ((fixed 1024 (by decide)).trans P.width) ((fixed 193 (by decide)).trans P.basis)
  have earlier (j : ℕ) (lo : 9≤j) (hi : j<L.src) : t.reals j=s.reals j :=
    (tm j lo (Or.inl hi) (Or.inl (by dsimp [A]; omega)) (Or.inl (by dsimp [A]; omega)) (Or.inl (by omega))).trans
      (mem j (Or.inl (by rwa [dt])))
  refine ⟨t,_,(assignmentsExec xs tape sketchPorts s).seq (eb.seq ((assignmentsExec xs tape fitPorts b).seq run)),
    ?_,fun j=>(earlier _ (by omega) (by have := j.isLt; omega)).trans (origin j),rows,
    fun j jl jh=>earlier _ (by omega) (by omega),
    ⟨ts.trans bs.samples,tc.trans bs.coins,to_.trans bs.output,(MachineAffineFrame.inputPos run (by decide)).trans bs.inputPos⟩⟩
  change 40+(_+(64+c))≤_
  unfold numericalCost; omega

def thin := Stmt.seq observed numerical

theorem thinExec {d n p N} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout d p N)
    (scale R : ℕ) (hd : 0<d) (hp : p≤d) (pos : 0<N) (X : AffineFit.Draws d N) (G : AffineFit.Seed d p)
    (P : Ports L s (AffineFit.steps d R (AffineFit.tolerance scale))) (dim : s.ints 0=d)
    (raw : ∀ z : Fin N,∀ j : Fin d,s.reals (L.raw+z.val*d+j)=X z j)
    (seed : ∀ i : Fin d,∀ j : Fin p,s.reals (L.seed+i.val*p+j)=G i j) :
    ∃ t c, Executes xs tape thin s t c ∧ c≤observedCost d N+numericalCost d p (AffineFit.steps d R (AffineFit.tolerance scale)) ∧
      inVec t L.origin (AffineFit.origin X) ∧ (∀ i : Fin p,inVec t (L.basis+i.val*d) (AffineFit.fit hp scale R X G i)) ∧
      (∀ j,10<j → j<L.heap → t.reals j=s.reals j) ∧ Streams s t := by
  obtain ⟨a,ha,oa,ca,mem,r,ri,io⟩ := observedExec xs tape s L P X hd pos dim raw
  have ga (i : Fin d) (j : Fin p) : a.reals (L.seed+i.val*p+j)=G i j := by
    have end_ := Nat.mul_le_mul_right p i.isLt
    rw [Nat.succ_mul] at end_
    exact (mem _ (by have := L.seedLo; omega) (by have := L.seedEnd; have := j.isLt; omega)).trans (seed i j)
  obtain ⟨t,c,ht,bc,orig,rows,tm,st⟩ := numericalExec xs tape a L scale R hd hp X G r ((ri 0).trans dim) ga oa ca
  exact ⟨t,_,ha.seq ht,Nat.add_le_add_left bc _,orig,rows,fun j jl jh=>(tm j jl jh).trans (mem j jl jh),
    ⟨st.samples.trans io.samples,st.coins.trans io.coins,st.output.trans io.output,st.inputPos.trans io.inputPos⟩⟩

end SeparatedGMM.MachineAffineGlobalFit
