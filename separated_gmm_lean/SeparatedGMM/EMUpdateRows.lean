import SeparatedGMM.EMUpdateRow
import SeparatedGMM.MachineEMProgram

/-! Pointwise numerical agreement for the actual complete M-step. All raw
moment inputs are the unnormalised sums from the same physical batch. -/
namespace SeparatedGMM.EMUpdateRows
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl ObservedEM
open MachineEMLayout (row Params)
variable {d k n : ℕ}

structure Raw (s : State) (m H : ℕ) (q : Parameters k d) (hmin : ℝ) (batch : Fin n→Point d) : Prop where
  mass : ∀ i : Fin k,s.reals (row m d i)=∑ b,resp H q hmin i (batch b)
  first : ∀ (i : Fin k) (j : Fin d),s.reals (row m d i+1+j)=∑ b,resp H q hmin i (batch b)*z q i (batch b) j
  second : ∀ i : Fin k,s.reals (row m d i+1+d)=∑ b,resp H q hmin i (batch b)*radiusSq q i (batch b)

structure Prefix (s u : State) (dep p m a : ℕ) (q : Parameters k d) : Prop where
  ints : IntFrame dep s u
  pc : u.ints (ptr 45)=row p d a
  mc : u.ints (ptr 46)=row m d a
  weight : ∀ i : Fin k,i.val<a → u.reals (row p d i)=(q.weight i:ℝ)
  center : ∀ (i : Fin k) (j : Fin d),i.val<a → u.reals (row p d i+1+j)=q.center i j
  scale : ∀ i : Fin k,i.val<a → u.reals (row p d i+1+d)=(q.scale i:ℝ)
  memory : ∀ j,EMUpdateRow.Clean j → (j<p ∨ row p d a≤j) → u.reals j=s.reals j

private theorem co {i j : ℕ} (h : i≤j) (d : ℕ) : i*(d+2)≤j*(d+2) := Nat.mul_le_mul_right _ h
private theorem last {j k : ℕ} (h : j<k) (d : ℕ) : j*(d+2)+1+d<k*(d+2) := by
  have b := co h d; rw [Nat.succ_mul] at b; omega

def code := many [.op (.move 45 40),.op (.move 46 41),.bounded .comps EMUpdateRow.code]

theorem same : code=MachineEMProgram.updateRows := rfl

theorem execute {budget : ℕ} (xs : List Bool) (tape : Tape d budget) (dep : ℕ) (s : State) {p m : ℕ}
    (pc : s.ints (ptr 40)=p) (mc : s.ints (ptr 41)=m) (hp : 22<p) (hm : 22<m)
    (apart : p+k*(d+2)≤m ∨ m+k*(d+2)≤p)
    (f : Fixed s) (hz : readR s 0=0) (N : readR s 2=n) (D : readR s 3=d)
    (hdi : s.ints 0=d) (hki : s.ints 1=k) (hd : 0<d) (hk : 0<k) (hn : 0<n) (H : ℕ)
    (q : Parameters k d) {hmin : ℝ} (hminp : 0<hmin) (batch : Fin n→Point d)
    (par : Params s p q) (raw : Raw s m H q hmin batch) (ok : Accepted q (moments (resp H q hmin) q batch)) :
    ∃ t, Runs xs tape MachineEMProgram.updateRows dep s t ∧
      Params t p (update hk hn H q hmin hminp batch) ∧ IntFrame dep s t ∧
      (∀ j,EMUpdateRow.Clean j → (j<p ∨ p+k*(d+2)≤j) → t.reals j=s.reals j) := by
  let a := move s 45 40
  let b := move a 46 41
  let out := update hk hn H q hmin hminp batch
  let P := fun (i : ℕ) (u : State) => Prefix s u dep p m i out
  have init : P 0 b := by
    refine ⟨?_,?_,?_,by simp,by simp,by simp,fun _ _ _ => rfl⟩
    · intro j h; simp [b,a,move,setI,write,h.1,h.2.1]
    · simp [row,b,a,move,setI,write,show ptr 45≠ptr 46 by decide,pc]
    · simp [row,b,a,move,setI,write,show ptr 41≠ptr 45 by decide,mc]
  have ctl : b.ints Bound.comps.reg=k := (init.ints 1 (protected_low (by decide))).trans hki
  obtain ⟨t,ex,endp⟩ := count (xs:=xs) (tape:=tape) (body:=EMUpdateRow.code) (dep:=dep) ctl P init
    (fun j u r h => by
      refine ⟨?_,?_,?_,h.weight,h.center,h.scale,h.memory⟩
      · intro l hl; simpa [setI,write,hl.2.2.2 dep le_rfl] using h.ints l hl
      · simpa [setI,write,ptr_ne_counter] using h.pc
      · simpa [setI,write,ptr_ne_counter] using h.mc)
    (fun j hj u h => by
      let i : Fin k := ⟨j,hj⟩
      have lastj := last hj d
      have pr : 22<row p d j := by unfold row; omega
      have mr : 22<row m d j := by unfold row; omega
      have fu := h.ints.fixed f
      have reg (l : ℕ) (hl : l≤22) (clean : EMUpdateRow.Clean l) : readR u l=readR s l := by
        change u.reals (u.ints (ptr l))=s.reals (s.ints (ptr l))
        rw [fu l hl,f l hl,h.memory l clean (by omega)]
      have inpar (l : ℕ) (hl : row p d j≤l) : u.reals l=s.reals l :=
        h.memory l (EMUpdateRow.clean_high (by omega)) (Or.inr hl)
      have inmom (l : ℕ) (lo : row m d j≤l) (hi : l≤row m d j+1+d) : u.reals l=s.reals l := by
        apply h.memory _ (EMUpdateRow.clean_high (by omega))
        unfold row at *; omega
      obtain ⟨v,ev,hv⟩ := EMUpdateRow.execute xs tape (dep+1) u h.pc h.mc pr mr
        (by unfold row; omega) fu ((reg 0 (by decide) (by unfold EMUpdateRow.Clean; decide)).trans hz)
        ((reg 2 (by decide) (by unfold EMUpdateRow.Clean; decide)).trans N) ((reg 3 (by decide) (by unfold EMUpdateRow.Clean; decide)).trans D)
        ((h.ints _ (protected_low (by decide))).trans hdi) hd hk hn H q hminp batch i
        (fun l => (inpar _ (by omega)).trans (par.center i l)) ((inpar _ (by omega)).trans (par.scale i))
        ((inmom _ le_rfl (by omega)).trans (raw.mass i))
        (fun l => (inmom _ (by omega) (by omega)).trans (raw.first i l))
        ((inmom _ (by omega) le_rfl).trans (raw.second i)) ok
      refine ⟨v,ev,hv.ints _ protected_outer,?_,?_,?_,?_,?_,?_,?_⟩
      · intro l hl; exact (hv.ints l hl.deeper).trans (h.ints l hl)
      · rw [hv.pc,MachineEMLayout.row_succ]
      · rw [hv.mc,MachineEMLayout.row_succ]
      · intro l hl
        by_cases eq : l.val=j
        · have e : l=i := Fin.ext eq; subst l; exact hv.weight
        · have prev := last (show l.val<j by omega) d
          exact (hv.mem _ (EMUpdateRow.clean_high (by unfold row; omega)) (Or.inl (by unfold row; omega))).trans (h.weight l (by omega))
      · intro l c hl
        by_cases eq : l.val=j
        · have e : l=i := Fin.ext eq; subst l; exact hv.center c
        · have prev := last (show l.val<j by omega) d
          exact (hv.mem _ (EMUpdateRow.clean_high (by unfold row; omega)) (Or.inl (by unfold row; omega))).trans (h.center l c (by omega))
      · intro l hl
        by_cases eq : l.val=j
        · have e : l=i := Fin.ext eq; subst l; exact hv.scale
        · have prev := last (show l.val<j by omega) d
          exact (hv.mem _ (EMUpdateRow.clean_high (by unfold row; omega)) (Or.inl (by unfold row; omega))).trans (h.scale l (by omega))
      · intro l hc hr
        rw [MachineEMLayout.row_succ] at hr
        have lim : p≤row p d j := by unfold row; omega
        exact (hv.mem _ hc (by omega)).trans (h.memory _ hc (by omega)))
  refine ⟨t,?_,⟨fun i => endp.weight i i.isLt, fun i l => endp.center i l i.isLt,
    fun i => endp.scale i i.isLt⟩,endp.ints,endp.memory⟩
  rw [←same]
  exact (runsMove s 45 40 dep).seq ((runsMove a 46 41 dep).seq (ex.seq (Runs.done t dep)))

theorem noReads (N : Bound → ℕ) : MachineEMProgram.updateRows.reads N=0 := by
  rw [←same]
  simp [code,EMUpdateRow.code,EMUpdateRow.tailOps,EMUpdatePrepare.ops,EMUpdateMeans.code,
    EMUpdateMeans.body,MachineEMLayout.scalePointer,MachineEMLayout.advanceByDimension,many,
    Block.reads,Op.reads,command,finalizeMeanOps,finalizeScaleOps,finalizeWeightOps,Scalar.op]

/-- The same execution preserves all three streams and serializes the updated
parameters. The bound is valid for the actual public register contents. -/
theorem serialized_resources {budget : ℕ} (xs : List Bool) (tape : Tape d budget) (dep p : ℕ)
    (s t : State) (q : Parameters k d) (cap : s.samples≤budget)
    (ex : Runs xs tape MachineEMProgram.updateRows dep s t) (out : Params t p q)
    (ints : IntFrame dep s t) :
    ∃ c, Executes xs tape (MachineEMProgram.updateRows.compile dep) s t c ∧
      c≤MachineEMProgram.updateRows.cost d (fun b => s.ints b.reg) ∧ t.samples=s.samples ∧
      MachineEMLoops.Frame dep s t ∧ t.ints 10=s.ints 10 ∧
      MachineBuffer.words t.reals p (k*(d+2))=q.words := by
  obtain ⟨c,ec⟩ := ex
  have h := MachineEMTrace.resources xs tape _ dep (fun b => s.ints b.reg) s t c (fun _ => rfl)
    (by rwa [noReads,Nat.add_zero]) ec
  obtain ⟨bc,hi,fr,lo⟩ := h
  rw [noReads,Nat.add_zero] at hi
  exact ⟨c,ec,bc,by omega,fr,ints _ (protected_low (by decide)),out.serial⟩

end SeparatedGMM.EMUpdateRows
