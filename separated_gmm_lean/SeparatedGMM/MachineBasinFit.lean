import SeparatedGMM.MachineBasinComponent

/-! A single fixed finite machine computes every component of the pilot
estimator and retains them in EM's component-major flat array. -/
noncomputable section
namespace SeparatedGMM.MachineBasinFit
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineBasin MachineBasinDispatch

def headPorts : List Assignment := [.copy 549 539,.const 523 10]
def zeroTarget : RBlock := .ops [.lit 523 0]
def program := Stmt.seq (assignments headPorts) (.seq zeroTarget.compile (countdown 549 component))
def bound (k d p N : ℕ) := 64+(componentBound d p N+24)*k+8

structure Result {k d : ℕ} (s : State) (base : ℕ) (q : Parameters k d) : Prop where
  weight : ∀ i : Fin k,s.reals (base+i.val*(d+2))=(q.weight i:ℝ)
  center : ∀ i : Fin k,∀ j : Fin d,s.reals (base+i.val*(d+2)+1+j.val)=q.center i j
  scale : ∀ i : Fin k,s.reals (base+i.val*(d+2)+1+d)=(q.scale i:ℝ)

structure Frame (s t : State) : Prop where
  ints : ∀ j : ℕ,j<520 ∨ 625<j → t.ints j=s.ints j
  stable : Stable s t

private structure At {k d p N : ℕ} (s t : State) (L : Layout) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d)
    (l : Fin N → Fin k) (X : Fin N → Point d) (hn : 0<N) (j : ℕ) : Prop where
  data : PilotData t L U o l X
  output : t.ints 543=L.result+j*(d+2)
  target : t.reals 10=(j:ℝ)
  weights : ∀ a : Fin k, a.val<j → t.reals (L.result+a.val*(d+2))=((BasinInitialization.fitGroups U o hn l X).weight a:ℝ)
  centers : ∀ a : Fin k,a.val<j → ∀ v : Fin d,t.reals (L.result+a.val*(d+2)+1+v.val)=(BasinInitialization.fitGroups U o hn l X).center a v
  scales : ∀ a : Fin k,a.val<j → t.reals (L.result+a.val*(d+2)+1+d)=((BasinInitialization.fitGroups U o hn l X).scale a:ℝ)
  frame : Frame s t

theorem execute {D n k d p N} (xs : List Bool) (tape : Tape D n) (s : State)
    (L : Layout) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (l : Fin N → Fin k) (X : Fin N → Point d)
    (hn : 0<N) (hd : 0<d) (perm : Permanent s L k d p N) (ord : Ordered L k d p N)
    (labels : ∀ j : Fin N,s.reals (L.labels+j.val)=((l j).val:ℝ))
    (trans : ∀ a : Fin d,∀ j : Fin N,s.reals (L.transposed+a.val*N+j.val)=X j a)
    (orig : ∀ j : Fin d,s.reals (L.origin+j.val)=o j)
    (mat : ∀ a : Fin p,∀ j : Fin d,s.reals (L.matrix+a.val*d+j.val)=U a j)
    (size : s.reals 20=(N:ℝ)) (dim : s.reals 18=(d:ℝ)) :
    ∃ t c, Executes xs tape program s t c ∧ c≤bound k d p N ∧
      Result t L.result (BasinInitialization.fitGroups U o hn l X) ∧ Frame s t := by
  let a := assigned s headPorts
  let b := zeroTarget.run a
  have ai (j : ℕ) (h1 : j≠549) (h2 : j≠523) : a.ints j=s.ints j := by
    simp [a,headPorts,assigned,Assignment.act,setI,write,h1,h2]
  have ap : a.ints 523=10 := rfl
  obtain ⟨cb,eb,bb⟩ := zeroTarget.exec xs tape a (by simp [zeroTarget,RBlock.valid,validOps,RealOp.ok])
  have Z := zeroTarget.frame a
  have bi (j) : b.ints j=a.ints j := congrFun Z.1 j
  have br (j : ℕ) (ne : j≠10) : b.reals j=s.reals j := by
    apply Z.2.2;intro v hv;simp [zeroTarget,RBlock.writes,RealOp.dest] at hv;subst v;exact ap ▸ ne
  have pdata : PilotData s L U o l X := ⟨labels,trans,orig,mat,size,dim,perm.count,perm.labels,perm.dimension,
    perm.transposed,perm.mean,perm.groups,perm.rank,perm.origin,perm.matrix⟩
  have pb := pdata.transfer ord (fun j lo hi ne => (bi j).trans (ai _ (by omega) (by omega)))
    (fun j lo hi=>br _ (by omega)) (br _ (by decide)) (br _ (by decide))
  have init : At s b L U o l X hn 0 := by
    refine ⟨pb,?_,?_,by simp,by simp,by simp,
      fun j hj => (bi j).trans (ai _ (by omega) (by omega)),⟨Z.2.1.samples,Z.2.1.coins,Z.2.1.output,Z.2.1.input⟩⟩
    · simp [bi,ai 543 (by decide) (by decide),perm.result]
    · simp [b,zeroTarget,RBlock.run,evalOps,RealOp.eval,setR,write,ap]
  have loopStep (j : ℕ) (jk : j<k) (v : State) (inv : At s v L U o l X hn j) (_ : v.ints 549=k-j) :
      ∃ t c, Executes xs tape component (setI v 549 (k-(j+1))) t c ∧ c≤componentBound d p N ∧
        At s t L U o l X hn (j+1) ∧ t.ints 549=k-(j+1) := by
    let u := setI v 549 (k-(j+1))
    let i : Fin k := ⟨j,jk⟩
    have ui (z : ℕ) (ne : z≠549) : u.ints z=v.ints z := by simp [u,setI,write,ne]
    have pu := inv.data.transfer ord (fun z lo hi _ => ui _ (by omega))
      (fun _ _ _ => rfl) rfl rfl
    have out : u.ints 543=L.result+j*(d+2) := (ui _ (by decide)).trans inv.output
    obtain ⟨t,c,ex,bc,C⟩ := componentExec xs tape u L U o l X i hn hd pu ord inv.target (by omega)
    have id (b : Fin k) (e : b.val=j) : b=i := Fin.ext e
    have prev (b : Fin k) (lt : b.val<j) : L.result+b.val*(d+2)+1+d<u.ints 543 := by
      have M := Nat.mul_le_mul_right (d+2) lt
      rw [Nat.succ_mul] at M;omega
    have neq (b : Fin k) (lt : b.val<j+1) : b.val=j ∨ b.val<j := by omega
    refine ⟨t,c,ex,bc,⟨C.data,?_,?_,?_,?_,?_,?_,inv.frame.stable.trans
      ⟨C.stable.samples,C.stable.coins,C.stable.output,C.stable.input⟩⟩,?_⟩
    · rw [C.next,out,Nat.succ_mul];omega
    · simpa [i] using C.target
    · intro b lt
      rcases neq b lt with hj|hj
      · subst j;simpa only [out,id b rfl] using C.weight
      · exact (C.earlier _ (by omega) (by have h:=prev b hj;omega)).trans (inv.weights b hj)
    · intro b lt z
      rcases neq b lt with hj|hj
      · subst j;simpa only [out,id b rfl] using C.center z
      · have hz:=z.isLt;exact (C.earlier _ (by omega) (by have h:=prev b hj;omega)).trans (inv.centers b hj z)
    · intro b lt
      rcases neq b lt with hj|hj
      · subst j;simpa only [out,id b rfl] using C.scale
      · exact (C.earlier _ (by omega) (prev b hj)).trans (inv.scales b hj)
    · intro z hz; exact (C.ints z (by omega)).trans ((ui _ (by omega)).trans (inv.frame.ints z hz))
    · rw [C.ints 549 (by decide)];simp [u,setI,write]
  obtain ⟨t,ct,et,bt,last,_⟩ := finiteLoop xs tape component 549 k (componentBound d p N)
    (fun i v=>At s v L U o l X hn i) loopStep 0 (Nat.zero_le _) b init (by simpa only [Nat.sub_zero,bi 549] using perm.groups)
  refine ⟨t,_,(assignmentsExec xs tape headPorts s).seq (eb.seq et),?_,
    ⟨fun i=>last.weights i i.isLt,fun i=>last.centers i i.isLt,fun i=>last.scales i i.isLt⟩,last.frame⟩
  change 8*2+(cb+ct)≤_
  have cap : zeroTarget.cap=8 := by decide
  simp only [Nat.sub_zero] at bt
  unfold bound;omega

theorem costBound (k d p N : ℕ) : bound k d p N ≤ 2000*(k+d+p+N+1)^3 := by
  rw [bound,componentBound,storeBound,MachineBasinProject.costFormula]
  ring_nf
  omega

end SeparatedGMM.MachineBasinFit
