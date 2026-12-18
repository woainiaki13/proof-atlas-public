import SeparatedGMM.MachineGroupMergeAllocate
import SeparatedGMM.MachineGroupMergeEdges
import SeparatedGMM.MachineGroupMergeGather

/-! Literal end-to-end duplicate removal from the actual flat saved record
array, including deterministic truncation and zero padding on every history. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMerge
open Machine MachineCompiler PhaseRecovery MachineAnnulusFloodSweep

def program := Stmt.seq allocate (.seq MachineGroupMergeEdges.program (.seq flagsProgram MachineGroupMergeGather.program))
def budget (a : Fin 6 → ℕ) := allocationCost.eval a+MachineGroupMergeEdges.bound (a 1) (a 0)+
  flagsBound (a 0)+MachineGroupMergeGather.bound (a 1) (a 0) (a 4)

structure MergeFrame (s t : State) (heap m d k : ℕ) : Prop where
  output : t.ints 1121=heap
  count : t.ints 1127=countBase m d k heap
  inputs : ∀ j : ℕ,j<18 ∨ (1090≤j ∧ j≤1095) → t.ints j=s.ints j
  prefixData : ∀ j : ℕ,32≤j → j<heap → t.reals j=s.reals j
  io : MachineAnnulusScan.IO s t

theorem execute {D n d} (xs : List Bool) (tape : Tape D n) (s : State)
    (l : List (Estimate (Vec d))) (threshold : ℝ) (k src dp heap : ℕ)
    (size : s.ints 1090=l.length) (dim : s.ints 1091=d) (record : s.ints 1092=src) (scale : s.ints 1093=dp)
    (groups : s.ints 1094=k) (out : s.ints 1095=heap) (ss : 32≤src) (ds : 32≤dp) (th : dp<heap)
    (sep : src+l.length*(d+1)≤heap) (value : s.reals dp=threshold)
    (points : ∀ i : Fin l.length,∀ j : Fin d,s.reals (src+i.val*(d+1)+j.val)=(l.get i).center j)
    (scales : ∀ i : Fin l.length,s.reals (src+i.val*(d+1)+d)=(l.get i).scale) :
    ∃ t c,Executes xs tape program s t c ∧ c≤budget (arguments s) ∧ MergeFrame s t heap l.length d k ∧
      ∀ i : Fin k,∀ j : Fin d,t.reals (heap+i.val*d+j.val)=HighReadout.centers k l threshold i j := by
  let m:=l.length
  let a:=arguments s
  have a0 : a 0=m := size
  have a1 : a 1=d := dim
  have a2 : a 2=src := record
  have a3 : a 3=dp := scale
  have a4 : a 4=k := groups
  have a5 : a 5=heap := out
  obtain ⟨b,eb,ports,low,data_⟩ := allocateExec xs tape s
  change PortTable b (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) at ports
  rw [a0,a1,a2,a3,a4,a5] at ports
  let safe : 32≤heap := by omega
  let A := arena m d k heap safe
  let adj:=adjBase m d k heap
  let flags:=flagBase m d k heap
  let count:=countBase m d k heap
  have heapLo : heap≤flags := by change heap≤heap+k*d;omega
  have flagsEnd : flags+m≤adj := le_rfl
  obtain ⟨u,cu,eu,bu,E,edges⟩ := MachineGroupMergeEdges.execute xs tape b l threshold src adj dp
    ports.size ports.width ports.source ports.adjacency ports.threshold (by omega) (by omega) (by omega)
    (by omega) (data_.1 ▸ value) (fun i j=>data_.1 ▸ points i j) (fun i=>data_.1 ▸ scales i)
  have ei (j : ℕ) (hj : 1100≤j ∧ j≤1104 ∨ 1120≤j ∧ j≤1127) : u.ints j=b.ints j :=
    E.ints j (by unfold MachineGroupMergeEdges.kept;omega)
  have fu : FlagPorts u A adj flags count := ⟨(ei _ (by decide)).trans ports.size,(ei _ (by decide)).trans ports.adjacency,
    (ei _ (by decide)).trans ports.flags,(ei _ (by decide)).trans ports.aux,(ei _ (by decide)).trans ports.old,
    (ei _ (by decide)).trans ports.dest,(ei _ (by decide)).trans ports.radius,(ei _ (by decide)).trans ports.count⟩
  obtain ⟨v,cv,ev,bv,keys,vi,vr,vio⟩ := flagsExec xs tape u A (mergeGraph l threshold) adj flags count fu (safeArena m d k heap safe) edges
  have vi' (j : ℕ) (hj : 1100≤j ∧ j≤1104 ∨ 1120≤j ∧ j≤1127) : v.ints j=b.ints j :=
    (vi _ (by unfold flagReg;omega)).trans (ei _ hj)
  have saved (j : ℕ) (lo : 32≤j) (lt : j<heap) : v.reals j=s.reals j :=
    (vr _ lo (by omega)).trans ((E.cells _ (by omega) (Or.inl (by omega))).trans (congrFun data_.1 j))
  let X (i : Fin l.length) : Point d := WithLp.ofLp (l.get i).center
  obtain ⟨t,ct,et,bt,T,vals⟩ := MachineGroupMergeGather.execute xs tape v (finalKeys l threshold) X src heap flags
    ((vi' _ (by decide)).trans ports.size) ((vi' _ (by decide)).trans ports.width) ((vi' _ (by decide)).trans ports.source)
    ((vi' _ (by decide)).trans ports.groups) ((vi' _ (by decide)).trans ports.output) ((vi' _ (by decide)).trans ports.flags)
    (by omega) sep le_rfl (fun i j => by
      have len := Nat.mul_le_mul_right (d+1) i.isLt;rw [Nat.succ_mul] at len;have lt:=j.isLt
      exact (saved _ (by omega) (by omega)).trans (points i j)) keys
  have tio : MachineAnnulusScan.IO v t := ⟨T.samples,T.coins,T.inputPos,T.output⟩
  have bio : MachineAnnulusScan.IO s b := ⟨data_.2.2.1,data_.2.2.2.1,data_.2.1,data_.2.2.2.2⟩
  have uio : MachineAnnulusScan.IO b u := ⟨E.samples,E.coins,E.inputPos,E.output⟩
  refine ⟨t,_,eb.seq (eu.seq (ev.seq et)),?_,⟨(T.ints _ (by decide)).trans ((vi' _ (by decide)).trans ports.output),
    (T.ints _ (by decide)).trans ((vi' _ (by decide)).trans ports.count),?_,
    fun j lo lt => (T.cells _ (by omega) (Or.inl lt)).trans (saved j lo lt),((bio.trans uio).trans vio).trans tio⟩,?_⟩
  · change allocationCost.eval a+(cu+(cv+ct))≤budget a
    unfold budget;rw [a0,a1,a4]
    change cu≤MachineGroupMergeEdges.bound d m at bu
    change ct≤MachineGroupMergeGather.bound d m k at bt
    omega
  · intro j hj
    exact (T.ints j (Or.inl (by omega))).trans ((vi j (by unfold flagReg;omega)).trans
      ((E.ints j (by unfold MachineGroupMergeEdges.kept;omega)).trans (low _ (by omega))))
  · intro i j
    rw [centersEq];exact vals i j

/-- On the event supplied by the phase theorem the emitted coordinates are
rough centers for every component, with one common relabeling. -/
theorem matched {k d : ℕ} (P : Parameters k d) (l : List (Estimate (Vec d))) {D a e : ℝ}
    (s : State) (base : ℕ)
    (saved : ∀ i : Fin k,∀ j : Fin d,s.reals (base+i.val*d+j.val)=HighReadout.centers k l D i j)
    (good : ∃ τ : Fin (finalKeys l D).card ≃ Fin k,∀ j,
      Fits (fun i=>AffineSampling.vec (P.center i)) (fun i=>(P.scale i:ℝ)) a e (representatives l D j) (τ j)) :
    LowReadout.matched P a (fun i j => s.reals (base+i.val*d+j.val)) := by
  rw [show (fun (i : Fin k) (j : Fin d)=>s.reals (base+i.val*d+j.val))=HighReadout.centers k l D
    from funext (fun i=>funext (saved i))]
  exact HighReadout.ofFits P l good

theorem flagsPolynomial (m : ℕ) :
    flagsBound m≤(2*MachineRealFold.cost MachineGroupKey.addBit+5000)*(m+1)^4 := by
  unfold flagsBound MachineGroupMergeKey.price MachineAnnulusAdjacency.encodeBudget MachineAnnulusComponent.budget
    MachineAnnulusFloodTurns.turnBudget MachineGroupKey.charge MachinePairStats.cost
  ring_nf;omega

theorem polynomial : ∃ B e : ℕ,∀ a : Fin 6 → ℕ,budget a≤B*(a 0+a 1+a 4+1)^e := by
  obtain ⟨B,e,alloc⟩ := allocationPolynomial
  let K:=2*MachineRealFold.cost MachineGroupKey.addBit+5000
  refine ⟨B+K+1500,e+4,fun a=>?_⟩
  let q:=a 0+a 1+a 4+1
  have pos : 0<q := by dsimp [q];omega
  have upgrade (n : ℕ) (hn : n≤e+4) : q^n≤q^(e+4) := Nat.pow_le_pow_right pos hn
  have a0 : allocationCost.eval a≤B*q^(e+4) := (alloc a).trans (Nat.mul_le_mul_left B (upgrade e (by omega)))
  have e0 : MachineGroupMergeEdges.bound (a 1) (a 0)≤600*q^(e+4) :=
    (MachineGroupMergeEdges.polynomial ..).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp [q];omega) 3).trans (upgrade _ (by omega))))
  have f0 : flagsBound (a 0)≤K*q^(e+4) :=
    (flagsPolynomial _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp [q];omega) 4).trans (upgrade _ (by omega))))
  have g0 : MachineGroupMergeGather.bound (a 1) (a 0) (a 4)≤900*q^(e+4) :=
    (MachineGroupMergeGather.polynomial ..).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp [q];omega) 2).trans (upgrade _ (by omega))))
  change _≤(B+K+1500)*q^(e+4)
  unfold budget;rw [Nat.add_mul,Nat.add_mul];omega

end SeparatedGMM.MachineGroupMerge
