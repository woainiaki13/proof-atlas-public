import SeparatedGMM.MachineAffineLowRAM
import SeparatedGMM.MachineAffineGlobalFit

/-! Exact low global branch from the once-loaded prefix. Both the Gaussian sketch
and every raw observation are reused from the shared cache, with stable streams. -/
namespace SeparatedGMM.MachineAffineLowCached
open Machine MachineCompiler MachineSchedule MachineAffineLowRAMPlan MachineAffineLowRAMInput MachineAffineGlobalFit
open MachineAffineTranspose ProjectedCoarse MachinePhysicalInput

private theorem prefixRaw (k d sc R : ℕ) (A : Stage k (min d k)) :
    (FullInitialization.prefixLayout k d sc R A).raw=AffineSampling.sampleSize k d sc R+A.raw := by
  change AffineSampling.sampleSize k d sc R+d*0+(A.raw+0)=_; simp

theorem afterFit {d n} (xs : List Bool) (tape : Tape d n) (s u : State) (k sc R aux : ℕ)
    (A : Stage k (min d k)) (low : A=lowStage k (min d k) sc) (hd : 0<d) (hs : 0<sc) (hr : 0<R)
    (w : FullInitialization.Prefix k d sc R A)
    (regs : let B := FullInitialization.prefixLayout k d sc R A
            ∀ j : Fin 7,u.ints j=args d k sc R aux B.raw B.scalars j)
    (bank : readBank (FullInitialization.prefixLayout k d sc R A) u=w) :
    let B := FullInitialization.prefixLayout k d sc R A
    let N := AffineSampling.sampleSize k d sc R
    let L := allocate d k B.raw B.scalars N (prefixRoom k d sc R A).1 (prefixRoom k d sc R A).2
    let P := FullInitialization.fitted k d sc R A w
    let v := arguments d k sc R aux B.raw B.scalars
    ∀ {steps}, Result (steps:=steps) L s u P →
    ∃ t c, Executes xs tape MachineAffineLowRAM.code u t c ∧ c≤MachineAffineLowRAM.cost.eval v ∧
      MachinePilotAssembly.Materialized t P (FullInitialization.coarse k d sc R A w) ∧
      (∀ j,30≤j → j<L.tail → t.reals j=u.reals j) ∧ (∀ j,j<7 ∨ 1024≤j → t.ints j=u.ints j) ∧ Streams u t := by
  subst A
  intro B N L P v steps f
  let p := min d k
  let M := LowInitializer.sampleCount k p sc
  let S := lowStage k p sc
  have sv : vars u=v := by
    funext j; fin_cases j
    · exact regs 0
    · exact regs 1
    · exact regs 2
    · exact regs 3
    · exact regs 4
    · exact regs 5
    · exact regs 6
    · exact f.ports.width
    · exact f.ports.origin
    · exact f.ports.basis
    · exact f.ports.tail
  have room : N+M≤B.raw := (prefixRaw k d sc R S).ge
  have safe_ : Safe v := safe hd hs hr room
  have len : lowQ.eval v=M := lowQEq v
  have nth := empiricalEq v
  have rawBase_ : src v=30+B.scalars+N*d := by change 30+B.scalars+empirical.eval v*d=_; rw [nth]; rfl
  have raw (i : Fin M) (j : Fin d) : u.reals (src v+i.val*d+j.val)=w.2.1 i j := by
    have row := stageRow (sc:=sc) (R:=R) S u i j
    change (readBank B u).2.1 i j=u.reals (30+B.scalars+(N+i.val)*d+j.val) at row
    rw [bank] at row
    rw [rawBase_,row,Nat.add_mul]; congr 1; omega
  exact MachineAffineLowRAM.shaped xs tape u v sv safe_ rfl rfl rfl rfl len P w.2.1 f.origin f.basis raw

def code := Stmt.seq MachineAffineGlobalFit.code MachineAffineLowRAM.code

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k sc R aux : ℕ)
    (A : Stage k (min d k)) (low : A=lowStage k (min d k) sc) (hk : 0<k) (hd : 0<d) (hs : 0<sc) (hr : 0<R)
    (regs : let B := FullInitialization.prefixLayout k d sc R A
            ∀ j : Fin 7,s.ints j=args d k sc R aux B.raw B.scalars j) (width : s.ints 1024=min d k) :
    let B := FullInitialization.prefixLayout k d sc R A
    let w := readBank B s
    let v := arguments d k sc R aux B.raw B.scalars
    ∃ t c, Executes xs tape code s t c ∧
      c≤publicCost.eval (args d k sc R aux B.raw B.scalars)+MachineAffineLowRAM.cost.eval v ∧
      MachinePilotAssembly.Materialized t (FullInitialization.fitted k d sc R A w) (FullInitialization.coarse k d sc R A w) ∧
      (∀ j,30≤j → j<30+B.scalars+B.raw*d → t.reals j=s.reals j) ∧
      (∀ j,j<7 ∨ 1024≤j → t.ints j=s.ints j) ∧ Streams s t := by
  intro B w v
  obtain ⟨u,cu,hu,fu,result,bank⟩ := prefixExecute xs tape s k sc R aux A hk hd hs hr regs width
  have ur (j : Fin 7) := (result.public_ j).trans (regs j)
  obtain ⟨t,ct,ht,ft,made,mem,registers,io⟩ := afterFit xs tape s u k sc R aux A low hd hs hr w ur bank result
  have tail : 30+B.scalars+B.raw*d≤tailBase d k B.raw B.scalars (AffineSampling.sampleSize k d sc R) := by
    dsimp [tailBase,basisBase,poweredBase,tempBase,seedWork,matrixBase,meanBase,heapBase,MachineAffineGlobalFit.rawBase]; omega
  refine ⟨t,_,hu.seq ht,Nat.add_le_add fu ft,made,fun j lo hi=>(mem _ lo (hi.trans_le tail)).trans (result.cache _ (by omega) hi),
    fun j hj=>(registers j hj).trans ?_,⟨io.samples.trans result.streams.samples,io.coins.trans result.streams.coins,
      io.output.trans result.streams.output,io.inputPos.trans result.streams.inputPos⟩⟩
  exact hj.elim (fun lt=>result.public_ ⟨j,lt⟩) (result.metadata j)
end SeparatedGMM.MachineAffineLowCached
