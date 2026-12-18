import SeparatedGMM.MachineJacobiOffsets

/-! From a matrix buffer to the exact stored coefficients of its Jacobi rotation. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiPrepare
open Machine MachineInput MachineCompiler MachineEMArith MachineEMLoops MachineSigns JacobiLoop
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineJacobiPlane (Stored address index)
open MachineJacobiPivot (width)
open MachineJacobiOffsets (Offsets)
open MachineJacobiStride (word)
variable {m : ℕ}

def loadOps : List Atom := [.lit (ptr 0) 0,.copy (ptr 1) 800,.copy (ptr 2) 801,
  .copy (ptr 3) 802,.mov 810 802,.inc 810,.copy (ptr 4) 810]
def code := Stmt.seq MachineJacobiPivot.code (.seq MachineJacobiUnpack.code (.seq MachineJacobiOffsets.code
  (.seq (block loadOps) MachineJacobiRotation.code)))

def cap (n a u : ℕ) := 208*(n*n)+992+MachineJacobiOffsets.cap n a u

structure Frame (s t : State) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, j<703 → t.ints j=s.ints j
  cells : ∀ j,22<j → t.reals j=s.reals j

def coeff (s : State) := Jacobi.jacobiMatrix (s.reals 7) (s.reals 8) (word s 9)

def target (A : Mat m) := let i := (pivot A).1; let j := (pivot A).2
  if A i j=0 then 1 else blockRotation (A i i).re (A j j).re (A i j)

private theorem flat {s : State} {a : ℕ} {A : Mat m} (h : Stored s a A) (q : ℕ) (hq : q<width m*width m) :
    word s (a+2*q)=MachineJacobiPivot.flattened A q := by
  let ij := (MachineJacobiPivot.pairIndex m).symm ⟨q,hq⟩
  have eq : (MachineJacobiPivot.pairIndex m ij).val=q := by simp [ij]
  rw [MachineJacobiPivot.pairIndex_val] at eq
  rw [MachineJacobiPivot.flattened,MachineJacobiPivot.entry,dif_pos hq]
  convert h ij.1 ij.2 using 2
  simp only [address,index];rw [eq]

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A : Mat m) (a u : ℕ)
    (lo : 22<a) (st : Stored s a A) (fx : Fixed s) (un : s.ints 699=u) (an : s.ints 701=a)
    (dim : s.ints 700=width m) (sq : s.ints 702=width m*width m) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap (width m) a u ∧ Frame s t ∧ coeff t=target A ∧
      Offsets t (width m) a u (index (pivot A).1) (index (pivot A).2) := by
  let i := (pivot A).1
  let j := (pivot A).2
  have v (k : ℕ) (h : k<width m*width m) := flat st k h
  obtain ⟨b,cb,eb,cc,bf,iv⟩ := MachineJacobiPivot.execute xs tape s A a dim an sq (by omega)
    (fun k h => congrArg Complex.re (v k h)) (fun k h => congrArg Complex.im (v k h))
  have flatI : b.ints 711=index i*width m+index j := MachineJacobiUnpack.pivotLinear A _ iv
  have il : index i<width m := (finSumFinEquiv i).isLt
  have jl : index j<width m := (finSumFinEquiv j).isLt
  obtain ⟨g,cg,eg,gc,gi,gd,gr,gcol⟩ := MachineJacobiUnpack.execute xs tape b
    ((bf.ints 700 (by omega)).trans dim) jl flatI
  have gs (k : ℕ) (hk : k<703) : g.ints k=s.ints k := (gi k (by omega)).trans (bf.ints k (by omega))
  obtain ⟨v,cv,ev,vc,off,vi,vd⟩ := MachineJacobiOffsets.execute xs tape g
    ((gs 700 (by omega)).trans dim) ((gs 701 (by omega)).trans an) ((gs 699 (by omega)).trans un) gr gcol il jl
  have low (k : ℕ) (hk : k<703) : v.ints k=s.ints k := (vi k (by omega)).trans (gs k hk)
  have vf : Fixed v := fun k hk => (low _ (by unfold ptr;omega)).trans (fx k hk)
  have v0 : v.ints 180=0 := vf 0 (by decide)
  have v1 : v.ints 182=1 := vf 1 (by decide)
  have v2 : v.ints 184=2 := vf 2 (by decide)
  have v3 : v.ints 186=3 := vf 3 (by decide)
  have v4 : v.ints 188=4 := vf 4 (by decide)
  have words (k : ℕ) (hk : 22<k) : v.reals k=s.reals k :=
    (congrFun vd.1 k).trans ((congrFun gd.1 k).trans (bf.cells k (by omega)))
  let z := runBlock loadOps v
  have zi (k : ℕ) (hk : k≠810) : z.ints k=v.ints k := by simp [z,loadOps,runBlock,Atom.act,setI,setR,write,hk]
  have zf : Fixed z := fun k hk => (zi _ (by unfold ptr;omega)).trans (vf k hk)
  have highAddr (r c : Idx m) : 22<address a r c := by unfold address;omega
  have t1 : v.ints 800=address a i i := off.ai
  have t2 : v.ints 801=address a j j := off.aj
  have t3 : v.ints 802=address a i j := off.az
  have r (r c : Idx m) : v.reals (address a r c)=(A r c).re :=
    (words _ (highAddr r c)).trans (congrArg Complex.re (st r c))
  have im (r c : Idx m) : v.reals (address a r c+1)=(A r c).im :=
    (words _ (by have := highAddr r c;omega)).trans (congrArg Complex.im (st r c))
  have vals : readR z 0=0 ∧ readR z 1=(A i i).re ∧ readR z 2=(A j j).re ∧ MachineJacobiRotation.pivot z=A i j := by
    have different (r c : Idx m) (k : ℕ) (hk : k≤22) : address a r c≠k := by have := highAddr r c;omega
    have different' (r c : Idx m) (k : ℕ) (hk : k≤22) : address a r c+1≠k := by have := highAddr r c;omega
    simp (disch := decide) [MachineJacobiRotation.pivot,z,loadOps,runBlock,Atom.act,readR,realReg,setI,setR,write,
      vf 0 (by decide),vf 1 (by decide),vf 2 (by decide),vf 3 (by decide),vf 4 (by decide),
      t1,t2,t3,different,different',r,im,ptr,v0,v1,v2,v3,v4]
  obtain ⟨t,ct,et,tc,tf,mat⟩ := MachineJacobiRotation.execute xs tape z zf vals.1
  have ti (k : ℕ) (hk : k≠810) : t.ints k=v.ints k := (congrFun tf.ints k).trans (zi k hk)
  have offT : Offsets t (width m) a u (index i) (index j) := by
    rcases off with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    constructor <;> rw [ti _ (by decide)] <;> assumption
  have zCell (k : ℕ) (hk : 22<k) : z.reals k=v.reals k := by
    simp [z,loadOps,runBlock,Atom.act,setI,setR,write,vf 0 (by decide),vf 1 (by decide),vf 2 (by decide),
      vf 3 (by decide),vf 4 (by decide),show k≠0 by omega,show k≠1 by omega,show k≠2 by omega,
      show k≠3 by omega,show k≠4 by omega,ptr,v0,v1,v2,v3,v4]
  have io₁ : MachineBasinNearest.IO b g := ⟨gd.2.2.1,gd.2.2.2.1,gd.2.2.2.2,gd.2.1⟩
  have io₂ : MachineBasinNearest.IO g v := ⟨vd.2.2.1,vd.2.2.2.1,vd.2.2.2.2,vd.2.1⟩
  have io₃ : MachineBasinNearest.IO z t := ⟨tf.samples,tf.coins,tf.output,tf.inputPos⟩
  have bound : index i*width m+index j<width m*width m := by
    calc _ < (index i+1)*width m := by rw [Nat.add_mul,one_mul];omega
         _ ≤ _ := Nat.mul_le_mul_right _ il
  refine ⟨t,_,eb.seq (eg.seq (ev.seq ((blockExec xs tape loadOps v).seq et))),?_,
    ⟨bf.toIO.trans (io₁.trans (io₂.trans ((MachineBasinNearest.runIO loadOps v).trans io₃))),
     fun k hk => (ti k (by omega)).trans (low k hk),fun k hk => (tf.cells k hk).trans ((zCell k hk).trans (words k hk))⟩,?_,offT⟩
  · change cb+(cg+(cv+(56+ct)))≤_;unfold cap;omega
  · rw [vals.2.1,vals.2.2.1,vals.2.2.2] at mat
    have fixed : Fixed t := fun b hb => (congrFun tf.ints _).trans (zf b hb)
    simpa [coeff,MachineJacobiRotation.matrix,word,readR,realReg,fixed 7 (by decide),fixed 8 (by decide),
      fixed 9 (by decide),fixed 10 (by decide),target,i,j] using mat

end SeparatedGMM.MachineJacobiPrepare
