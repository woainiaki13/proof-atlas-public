import SeparatedGMM.MachineAnnulusComponent
import SeparatedGMM.MachineNatural

/-! Conventional 0/1 adjacency input for the component reader. A uniform scan
creates its complementary threshold matrix in separate real storage and
preserves the original graph for other roots and phases. -/
namespace SeparatedGMM.MachineAnnulusAdjacency
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns MachineAnnulusComponent

def puts : List Assignment := [.inc 377,.inc 380]
def cells := countdown 376 (.seq (.prim (.sub 377 381 380) rfl) (assignments puts))

private theorem cellsExec {d n} (xs : List Bool) (tape : Tape d n) (l : ℕ) (s : State)
    (cnt : s.ints 376=l) (one : realReg s 381=1) (ptr : s.ints 381=5)
    (dest : 8≤s.ints 377) (sep : s.ints 380+l≤s.ints 377) :
    ∃ t, Executes xs tape cells s t (48*l+8) ∧
      (∀ i<l, t.reals (s.ints 377+i)=1-s.reals (s.ints 380+i)) ∧
      (∀ j, j<s.ints 377 ∨ s.ints 377+l≤j → t.reals j=s.reals j) ∧
      (∀ j, j≠376 → j≠377 → j≠380 → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t := by
  induction l generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 376) cnt,by simp,fun _ _=>rfl,fun _ _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ l ih =>
    let a := setI s 376 l
    let b := setR a 377 (realReg a 381-realReg a 380)
    let z := assigned b puts
    have dec_ : Executes xs tape (.prim (.dec 376) rfl) s a 8 := by apply Executes.prim; simp [a,setI,step,place,cnt]
    have sub_ : Executes xs tape (.prim (.sub 377 381 380) rfl) a b 8 := .prim rfl
    have z377 : z.ints 377=s.ints 377+1 := by simp [z,puts,assigned,Assignment.act,b,a,setI,setR,write]
    have z380 : z.ints 380=s.ints 380+1 := by simp [z,puts,assigned,Assignment.act,b,a,setI,setR,write]
    have z381 : z.ints 381=5 := by simpa [z,puts,assigned,Assignment.act,b,a,setI,setR,write] using ptr
    have zkeep (j : ℕ) (ne : j≠s.ints 377) : z.reals j=s.reals j := by
      change write s.reals (s.ints 377) _ j=_; simp [write,ne]
    have val : z.reals (s.ints 377)=1-s.reals (s.ints 380) := by
      change write s.reals (s.ints 377) (s.reals (s.ints 381)-s.reals (s.ints 380)) (s.ints 377)=_
      simp [write,show s.reals (s.ints 381)=1 from one]
    have nz : ¬(Guard.zero 376).holds s := by change s.ints 376≠0; omega
    obtain ⟨t,run,inside,out,regs,io⟩ := ih z (by simp [z,puts,assigned,Assignment.act,b,a,setI,setR,write])
      (by simpa [realReg,z381,ptr,zkeep _ (show 5≠s.ints 377 by omega)] using one) z381 (by omega) (by omega)
    refine ⟨t,?_,?_,?_,?_,⟨io.samples,io.coins,io.inputPos,io.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq (sub_.seq (assignmentsExec xs tape puts b))) run using 1
      change _=8+(8+(8+16))+8+(48*l+8); omega
    · intro i hi; cases i with
      | zero => simpa [out _ (show s.ints 377<z.ints 377 ∨ _ by omega)] using val
      | succ i =>
        have eq := inside i (by omega)
        rw [z377,z380,zkeep _ (by omega)] at eq
        simpa +arith using eq
    · intro j outside
      rw [out _ (by omega)]; apply zkeep; omega
    · intro j p q rr; simpa [z,puts,assigned,Assignment.act,b,a,setI,setR,write,p,q,rr] using regs j p q rr

def setup : List Assignment := [.copy 377 366,.copy 380 379,.const 381 5]
def encode := Stmt.seq (MachineNatural.mul 376 356 356 377 378) (.seq (assignments setup)
  (.seq (.prim (.literal 381 1) rfl) (.seq cells (.prim (.literal 342 0) rfl))))
def encodeBudget (m : ℕ) := (40+32*m)*m+48*(m*m)+72

def edge {m} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i j : Fin m) : ℝ := if G.Adj i j then 1 else 0

theorem encodeExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (count : s.ints 356=m) (mat : s.ints 366=A.mat)
    (old : s.ints 367=A.old) (dst : s.ints 368=A.dest) (rad : s.ints 342=A.rad)
    (src : 8≤s.ints 379) (apart : s.ints 379+m*m≤A.mat) (after_ : A.mat+m*m≤A.rad)
    (given : ∀ i j : Fin m, s.reals (s.ints 379+i.val*m+j)=edge G i j) :
    ∃ t, Executes xs tape encode s t (encodeBudget m) ∧ Raw t A (fun i j=>1-edge G i j) 0 ∧
      (∀ j, j<376 ∨ 381<j → t.ints j=s.ints j) ∧
      (∀ j, 8≤j → j≠A.rad → (j<A.mat ∨ A.mat+m*m≤j) → t.reals j=s.reals j) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨a,ha,sz,ai,dat⟩ := MachineNatural.mulExec xs tape 376 356 356 377 378 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [count] at ha sz
  let b := assigned a setup
  let c := setR b 381 1
  have one : Executes xs tape (.prim (.literal 381 1) rfl) b c 8 := by apply Executes.prim; simp [c,step,place,setR]
  have base : c.ints 377=A.mat := (ai 366 (by decide) (by decide) (by decide)).trans mat
  have base' : c.ints 380=s.ints 379 := ai 379 (by decide) (by decide) (by decide)
  have cm (j : ℕ) (hj : 8≤j) : c.reals j=s.reals j := by change write a.reals 5 1 j=_; simp [write,show j≠5 by omega,dat.1]
  have low := A.matLow
  obtain ⟨e,run,values,out,ei,io⟩ := cellsExec xs tape (m*m) c sz
    (by change write a.reals 5 1 5=1; simp [write]) rfl (by rwa [base]) (by rwa [base,base'])
  let t := setR e 342 0
  have lit : Executes xs tape (.prim (.literal 342 0) rfl) e t 8 := by apply Executes.prim; simp [t,step,place,setR]
  have ek (j : ℕ) (hj : j<376 ∨ 381<j) : e.ints j=s.ints j := by
    rw [ei j (by omega) (by omega) (by omega)]
    simp [c,b,setup,assigned,Assignment.act,setI,setR,write,show j≠377 by omega,show j≠380 by omega,
      show j≠381 by omega,ai j (by omega) (by omega) (by omega)]
  have p := (ek 342 (by decide)).trans rad
  have tk (j : ℕ) (hj : j≠A.rad) : t.reals j=e.reals j := by simp [t,setR,write,p,hj]
  refine ⟨t,?_,⟨(ek _ (by decide)).trans count,(ek _ (by decide)).trans mat,(ek _ (by decide)).trans old,
    (ek _ (by decide)).trans dst,p,by simp [t,setR,write,p],?_⟩,ek,?_,
    ⟨io.samples.trans dat.2.2.1,io.coins.trans dat.2.2.2.1,io.inputPos.trans dat.2.1,io.output.trans dat.2.2.2.2⟩⟩
  · convert ha.seq ((assignmentsExec xs tape setup a).seq (one.seq (run.seq lit))) using 1
    change _=_+(24+(8+(_+8))); unfold encodeBudget; omega
  · intro i j
    have off := offset_lt i j
    have z := values (i.val*m+j.val) off
    rw [base,base',cm _ (by omega)] at z
    rw [tk _ (by omega)]
    simpa [Nat.add_assoc,given] using z.trans (congrArg (fun q : ℝ=>1-q) (by simpa [Nat.add_assoc] using given i j))
  · intro j hj ne outside; rw [tk j ne,out _ (by rwa [base]),cm j hj]

def command := Stmt.seq encode MachineAnnulusComponent.command

/-- A 0/1 adjacency matrix is sufficient for the generic graph branch.
The source matrix remains available after the component search. -/
theorem binaryComponentFrameExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root : Fin m)
    (count : s.ints 356=m) (mat : s.ints 366=A.mat) (old : s.ints 367=A.old) (dst : s.ints 368=A.dest)
    (rad : s.ints 342=A.rad) (src : 8≤s.ints 379) (apart : s.ints 379+m*m≤A.mat)
    (after_ : A.mat+m*m≤A.rad) (seed : s.ints 369=A.old+root)
    (given : ∀ i j : Fin m, s.reals (s.ints 379+i.val*m+j)=edge G i j) :
    ∃ t c, Executes xs tape command s t c ∧ c≤encodeBudget m+MachineAnnulusComponent.budget m ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (PhaseRecovery.component G root) i) ∧
      (∀ i j : Fin m, t.reals (s.ints 379+i.val*m+j)=edge G i j) ∧ MachineAnnulusScan.IO s t ∧
      (∀ j, j<30 → t.ints j=s.ints j) ∧ (∀ j, 8≤j → j<s.ints 379 → t.reals j=s.reals j) ∧
      s.ints 379 ≤ t.ints 367 := by
  obtain ⟨a,enc,raw,ints,mem,io⟩ := encodeExec xs tape s A G count mat old dst rad src apart after_ given
  have match_ : Encodes G (fun i j=>1-edge G i j) 0 := by
    intro i j _; by_cases h : G.Adj i j <;> simp [edge,h]
  obtain ⟨t,c,run,cap,flag,fr,rt⟩ := componentRawExec xs tape a A G _ 0 root match_ raw ((ints 369 (by decide)).trans seed)
  have om := A.oldMatrix; have dm := A.destMatrix
  have preserve (j : ℕ) (hj : 8≤j) (lo : j<A.mat) : t.reals j=s.reals j :=
    (fr.memory j ⟨hj,Or.inl (by omega),Or.inl (by omega)⟩).trans
      (mem j hj (by omega) (Or.inl lo))
  have orient (l : ℕ) : s.ints 379≤(orientation A l).old ∧ s.ints 379≤(orientation A l).dest := by
    induction l with
    | zero => exact ⟨by change s.ints 379≤A.old; omega,by change s.ints 379≤A.dest; omega⟩
    | succ l ih => exact ⟨ih.2,ih.1⟩
  refine ⟨t,encodeBudget m+c,enc.seq run,by omega,flag,?_,io.trans fr.toIO,
    fun j hj=>(fr.stable j (Or.inl (by omega))).trans (ints j (Or.inl (by omega))),
    fun j hj lo=>preserve j hj (by omega),by rw [rt.old]; exact (orient m).1⟩
  intro i j; have off := offset_lt i j
  rw [preserve _ (by omega) (by omega),given]

theorem binaryComponentExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root : Fin m)
    (count : s.ints 356=m) (mat : s.ints 366=A.mat) (old : s.ints 367=A.old) (dst : s.ints 368=A.dest)
    (rad : s.ints 342=A.rad) (src : 8≤s.ints 379) (apart : s.ints 379+m*m≤A.mat)
    (after_ : A.mat+m*m≤A.rad) (seed : s.ints 369=A.old+root)
    (given : ∀ i j : Fin m, s.reals (s.ints 379+i.val*m+j)=edge G i j) :
    ∃ t c, Executes xs tape command s t c ∧ c≤encodeBudget m+MachineAnnulusComponent.budget m ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (PhaseRecovery.component G root) i) ∧
      (∀ i j : Fin m, t.reals (s.ints 379+i.val*m+j)=edge G i j) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨t,c,ex,cap,flag,matrix,io,_⟩ := binaryComponentFrameExec xs tape s A G root count mat old dst rad src apart after_ seed given
  exact ⟨t,c,ex,cap,flag,matrix,io⟩

end SeparatedGMM.MachineAnnulusAdjacency
