import SeparatedGMM.MachineGroupMergeEdgesRow

/-! Construct the dense adjacency table consumed by the final merge graph
component scan, directly from the saved center-and-scale records. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeEdges
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasin MachineBasinNearest

def init : List Atom := [.mov 472 1101,.mov 473 1102,.mov 1107 1103,.mov 1108 1100,
    .num 482 0,.num 483 1,.num 1110 2,.num 1111 3,.num 1112 5,.num 1113 6,.lit 1111 1,.lit 1112 0]
def rowSetup : List Atom := [.mov 476 1102,.mov 1109 1100,.lit 1113 0]
def advance : List Atom := [.inc 473,.add 1112 1112 1111]
def one := Stmt.seq (block rowSetup) (.seq row (.seq (MachineNatural.add 473 1101 1114) (block advance)))
def program := Stmt.seq (block init) (countdown 1108 one)
def bound (d m : ℕ) := 96+((24+rowBound d m+(32*d+16)+16)+24)*m+8

abbrev kept (z : ℕ) := z≠472 ∧ z≠473 ∧ z≠476 ∧ z≠480 ∧ z≠481 ∧ z≠482 ∧ z≠483 ∧
  (z<1107 ∨ 1114<z)

structure Frame (s t : State) (dst len : ℕ) : Prop extends IO s t where
  ints : ∀ z, kept z → t.ints z=s.ints z
  cells : ∀ z, 7≤z → outside dst len z → t.reals z=s.reals z

private theorem rawExec {dim n d m} (xs : List Bool) (tape : Tape dim n) (s : State)
    (X : Fin m → Point d) (sc : Fin m → ℝ) (D : ℝ) (src dst cm : ℕ)
    (size : s.ints 1100=m) (width : s.ints 1101=d) (sp : s.ints 1102=src)
    (dp : s.ints 1103=dst) (cp : s.ints 1104=cm)
    (sl : 8≤src) (cl : 8≤cm) (sep : src+m*(d+1)≤dst) (de : cm<dst) (th : s.reals cm=D)
    (centers : ∀ i : Fin m,∀ z : Fin d,s.reals (src+i.val*(d+1)+z.val)=X i z)
    (scales : ∀ i : Fin m,s.reals (src+i.val*(d+1)+d)=sc i) :
    ∃ t c, Executes xs tape program s t c ∧ c≤bound d m ∧ Frame s t dst (m*m) ∧
      ∀ i j : Fin m,t.reals (dst+i.val*m+j.val)=mark i.val j.val (Parameters.dist₂ (X i) (X j)) (sc i) (sc j) D := by
  let inv (i : ℕ) (u : State) := Frame s u dst (i*m) ∧ Ready u d ∧ u.ints 473=src+i*(d+1) ∧
    u.ints 1107=dst+i*m ∧ u.reals 5=(i:ℝ) ∧ ∀ z : Fin m,z.val < i → ∀ j : Fin m,
      u.reals (dst+z.val*m+j.val)=mark z.val j.val (Parameters.dist₂ (X z) (X j)) (sc z) (sc j) D
  let a := runBlock init s
  have ai (z : ℕ) (hz : kept z) : a.ints z=s.ints z := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hz
    have ne (j : ℕ) (lo : 1107≤j) (hi : j≤1114) : z≠j := by omega
    simp [a,init,runBlock,Atom.act,setI,setR,write,h₀,h₁,h₅,h₆,ne]
  have start : inv 0 a := by
    refine ⟨⟨runIO _ _,ai,?_⟩,⟨width,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,?_,?_,?_,by simp⟩
    · intro j lo _;simp [a,init,runBlock,Atom.act,setI,setR,write,show j≠3 by omega,show j≠5 by omega]
    · simp [a,init,runBlock,Atom.act,setI,setR,write]
    · simpa using sp
    · simpa using dp
    · rfl
  have step (i : ℕ) (hi : i<m) (u : State) (ok : inv i u) (_ : u.ints 1108=m-i) :
      ∃ t c, Executes xs tape one (setI u 1108 (m-(i+1))) t c ∧ c≤24+rowBound d m+(32*d+16)+16 ∧
        inv (i+1) t ∧ t.ints 1108=m-(i+1) := by
    let ix : Fin m := ⟨i,hi⟩
    let v := setI u 1108 (m-(i+1))
    let a := runBlock rowSetup v
    obtain ⟨f,r,l,o,idx,old⟩ := ok
    have vi (j : ℕ) (h : j≠1108) : v.ints j=u.ints j := by simp [v,setI,write,h]
    have ai' (j : ℕ) (h : j≠476 ∧ j≠1109 ∧ j≠1108) : a.ints j=u.ints j := by
      simp [a,v,rowSetup,runBlock,Atom.act,setI,setR,write,h.1,h.2.1,h.2.2]
    have ar (j : ℕ) (h : j≠6) : a.reals j=u.reals j := by
      simp [a,v,rowSetup,runBlock,Atom.act,setI,setR,write,r.colPtr,h]
    have F (z : ℕ) (h : kept z) : a.ints z=s.ints z := (ai' _ (by unfold kept at h;omega)).trans (f.ints z h)
    have mem (z : ℕ) (lo : 7≤z) (hi : z<dst) := (ar z (by omega)).trans (f.cells z lo (Or.inl hi))
    have r' := r.transfer (fun j hj=>ai' _ (by omega)) (ar _ (by decide))
    have sa : a.ints 476=src := (f.ints 1102 (by decide)).trans sp
    have ca : a.ints 1109=m := (f.ints 1100 (by decide)).trans size
    have la := (ai' 473 (by decide)).trans l
    have da := (ai' 1107 (by decide)).trans o
    have za : a.reals 6=0 := by simp [a,v,rowSetup,runBlock,Atom.act,setI,setR,write,r.colPtr]
    have raw (b : Fin m) : src+b.val*(d+1)+d<dst := by
      have z := Nat.mul_le_mul_right (d+1) b.isLt; rw [Nat.succ_mul] at z; omega
    have yv (b : Fin m) (z : Fin d) : a.reals (src+b.val*(d+1)+z.val)=X b z :=
      (mem _ (by omega) (by have := raw b; have := z.isLt; omega)).trans (centers b z)
    have ys (b : Fin m) : a.reals (src+b.val*(d+1)+d)=sc b := (mem _ (by omega) (raw b)).trans (scales b)
    obtain ⟨b,q,eb,bq,rf,val⟩ := rowExec xs tape a i (X ix) X (sc ix) sc D (src+i*(d+1)) src (dst+i*m) cm
      r' (by omega) sl (by omega) cl (by have := raw ix;change src+i*(d+1)+d<dst at this;omega)
      (by omega) (by omega) la sa da ((F 1104 (by decide)).trans cp) ca ((ar _ (by decide)).trans idx) za
      ((mem _ (by omega) de).trans th) (yv ix) (ys ix) yv ys
    have bd := (rf.ints 1101 (by decide)).trans ((F _ (by decide)).trans width)
    obtain ⟨w,ew,wl,wi,wd⟩ := MachineNatural.addExec xs tape 473 1101 1114 b (by decide)
    rw [bd] at ew wl
    let t := runBlock advance w
    have ti (j : ℕ) (ne : j≠473) : t.ints j=w.ints j := by simp [t,advance,runBlock,Atom.act,setI,setR,write,ne]
    have br (z : ℕ) (h : keepRow z) (h₁ : z≠476 ∧ z≠1109 ∧ z≠1108) := (rf.ints z h).trans (ai' z h₁)
    have ti' (z : ℕ) (a₀ : z≠473 ∧ z≠1114) (h : keepRow z) (av : z≠476 ∧ z≠1109 ∧ z≠1108) :=
      (ti z a₀.1).trans ((wi z a₀.2 a₀.1).trans (br z h av))
    have wptr (z : ℕ) (hz : z=1111 ∨ z=1112) : w.ints z=u.ints z :=
      (wi z (by omega) (by omega)).trans (br z (by unfold keepRow keepKernel;omega) (by omega))
    have rowPtr := (wptr 1112 (by decide)).trans r.rowPtr
    have unitPtr := (wptr 1111 (by decide)).trans r.unitPtr
    have tr (z : ℕ) (ne : z≠5) : t.reals z=b.reals z := by
      simp [t,advance,runBlock,Atom.act,setI,setR,write,rowPtr,ne,wd.1]
    have bsmall (z : ℕ) (lo : 3≤z) (hi : z<6) : b.reals z=u.reals z :=
      (rf.cells z lo (by omega) (Or.inl (by omega))).trans (ar z (by omega))
    have wone := (congrFun wd.1 3).trans ((bsmall _ (by decide) (by decide)).trans r.unit)
    have wrow := (congrFun wd.1 5).trans ((bsmall _ (by decide) (by decide)).trans idx)
    have run := (blockExec xs tape rowSetup v).seq (eb.seq (ew.seq (blockExec xs tape advance w)))
    have uio : IO u a := (show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO _ _)
    have bio : IO b w := ⟨wd.2.2.1,wd.2.2.2.1,wd.2.2.2.2,wd.2.1⟩
    refine ⟨t,_,run,?_,⟨⟨(((f.toIO.trans uio).trans rf.toIO).trans bio).trans (runIO _ _),?_,?_⟩,
      r.transfer (fun z hz=>ti' _ (by omega) (by unfold keepRow keepKernel;omega) (by omega))
      ((tr _ (by decide)).trans (bsmall _ (by decide) (by decide))),?_,?_,?_,?_⟩,?_⟩
    · change 8*3+(q+(32*d+16+8*2))≤_;omega
    · intro z hz; apply Eq.trans _ (f.ints z hz);apply ti' z <;> unfold kept at hz <;> first | unfold keepRow keepKernel;omega | omega
    · intro z lo out_; unfold outside at out_;rw [Nat.succ_mul] at out_
      exact (tr _ (by omega)).trans ((rf.cells z (by omega) (by omega) (by unfold outside;omega)).trans
        ((ar _ (by omega)).trans (f.cells z lo (by unfold outside;omega))))
    · have bl := (rf.ints 473 (by decide)).trans la
      simp +arith [t,advance,runBlock,Atom.act,setI,setR,write,wl,bl,Nat.succ_mul]
    · rw [ti _ (by decide),wi _ (by decide) (by decide),rf.dest,Nat.succ_mul];omega
    · simp [t,advance,runBlock,Atom.act,setI,setR,realReg,write,rowPtr,unitPtr,wrow,wone]
    · intro z hz j;rw [tr _ (by omega)]
      by_cases eq : z.val=i
      · simpa [show z=ix from Fin.ext eq,ix] using val j
      have prev := Nat.mul_le_mul_right m (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at prev
      exact (rf.cells _ (by omega) (by omega) (Or.inl (by have := j.isLt;omega))).trans
        ((ar _ (by omega)).trans (old z (by omega) j))
    · rw [ti _ (by decide),wi _ (by decide) (by decide),rf.ints _ (by decide)]
      simp [a,v,rowSetup,runBlock,Atom.act,setI,setR,write]
  have cnt : a.ints 1108=m := size
  obtain ⟨t,fee,et,bfee,⟨fr,_,_,_,_,vals⟩,_⟩ := finiteLoop xs tape one 1108 m _ inv step 0 (by omega) a start (by simpa using cnt)
  refine ⟨t,_,(blockExec xs tape init s).seq et,?_,fr,fun i=>vals i i.isLt⟩
  change 8*12+fee≤_;simp only [Nat.sub_zero] at bfee; unfold bound;omega

/-- The contiguous output matrix is the graph of the paper, including its
loopless convention. Identical centers at distinct positions remain distinct
vertices. Inputs may be empty or have arbitrary signed scales and threshold. -/
theorem execute {dim n d} (xs : List Bool) (tape : Tape dim n) (s : State)
    (data : List (PhaseRecovery.Estimate (EuclideanSpace ℝ (Fin d)))) (D : ℝ)
    (src dst cm : ℕ) (size : s.ints 1100=data.length) (width : s.ints 1101=d)
    (sp : s.ints 1102=src) (dp : s.ints 1103=dst) (cp : s.ints 1104=cm)
    (sl : 8≤src) (cl : 8≤cm) (sep : src+data.length*(d+1)≤dst) (de : cm<dst) (th : s.reals cm=D)
    (centers : ∀ i : Fin data.length,∀ z : Fin d,s.reals (src+i.val*(d+1)+z.val)=(data.get i).center z)
    (scales : ∀ i : Fin data.length,s.reals (src+i.val*(d+1)+d)=(data.get i).scale) :
    ∃ t c, Executes xs tape program s t c ∧ c≤bound d data.length ∧ Frame s t dst (data.length*data.length) ∧
      ∀ i j : Fin data.length,t.reals (dst+i.val*data.length+j.val)=
        MachineAnnulusAdjacency.edge (PhaseRecovery.mergeGraph data D) i j := by
  let X (i : Fin data.length) (z : Fin d) := (data.get i).center z
  have eq (i : Fin data.length) : AffineSampling.vec (X i)=(data.get i).center := by ext; rfl
  obtain ⟨t,c,ex,bc,f,out⟩ := rawExec xs tape s X (fun i=>(data.get i).scale) D src dst cm size width sp dp cp
    sl cl sep de th centers scales
  refine ⟨t,c,ex,bc,f,fun i j=>?_⟩
  rw [out,BasinNearest.euclDist,eq,eq]
  simp only [mark,MachineAnnulusAdjacency.edge,PhaseRecovery.mergeGraph,PhaseRecovery.near,Fin.val_ne_iff]

theorem polynomial (d m : ℕ) : bound d m≤600*(d+m+1)^3 := by
  unfold bound rowBound cellBound distCost
  ring_nf; omega

end SeparatedGMM.MachineGroupMergeEdges
