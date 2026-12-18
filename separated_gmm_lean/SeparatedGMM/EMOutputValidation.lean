import SeparatedGMM.EMValidationScan
import SeparatedGMM.MachineEMProgram
import SeparatedGMM.MachineEMTrace

/-! A uniform total checker for an arbitrary raw real output buffer. Scratch
cells follow the last declared word, so all candidate words survive the scan. -/
noncomputable section
namespace SeparatedGMM.EMOutputValidation
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
open MachineEMLayout (Params row)
variable {d k n : ℕ}

def Valid (r : ℕ→ℝ) (p k d : ℕ) :=
  (∑ i∈Finset.range k,r (row p d i))=1 ∧ ∀ i < k,EMValidationScan.Good r p d i

theorem valid_iff (s : State) (p k d : ℕ) : Valid s.reals p k d ↔ ∃ q : Parameters k d,Params s p q := by
  constructor
  · rintro ⟨sum_,good⟩
    let q : Parameters k d := {
      weight := fun i => ⟨s.reals (row p d i),(good i i.isLt).1⟩
      center := fun i j => s.reals (row p d i+1+j)
      scale := fun i => ⟨s.reals (row p d i+1+d),(good i i.isLt).2.le⟩
      total := by apply NNReal.eq; rw [←Fin.sum_univ_eq_sum_range] at sum_; simpa using sum_
      positive := fun i => (good i i.isLt).2 }
    exact ⟨q,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  · rintro ⟨q,hq⟩
    constructor
    · rw [←Fin.sum_univ_eq_sum_range]; calc
        ∑ i : Fin k,s.reals (row p d i)=∑ i,(q.weight i:ℝ) := Finset.sum_congr rfl (fun i _ => hq.weight i)
        _ = 1 := by exact_mod_cast q.total
    · intro i hi; let j : Fin k := ⟨i,hi⟩
      exact ⟨(hq.weight j).symm ▸ (q.weight j).coe_nonneg,(hq.scale j).symm ▸ (q.positive j : (0:ℝ)<q.scale j)⟩

def checks := [EMValidationRow.check true 21 1,EMValidationRow.check true 1 21]
def code := many (EMValidationLayout.ops++[.bounded .comps EMValidationRow.code]++checks)

structure Effect (s t : State) (p k d : ℕ) : Prop where
  flag : t.ints 10=0 ↔ s.ints 10=0 ∧ Valid s.reals p k d
  low : ∀ j,j<180 → j≠10 → t.ints j=s.ints j
  mem : ∀ j,j<p+k*(d+2) → t.reals j=s.reals j

theorem execute (xs : List Bool) (tape : Tape d n) (s : State) (dep k p : ℕ)
    (di : s.ints 0=d) (ki : s.ints 1=k) (base : s.ints 9=p) :
    ∃ t,Runs xs tape code dep s t ∧ Effect s t p k d := by
  let e := p+k*(d+2)
  obtain ⟨a,ea,ha⟩ := EMValidationLayout.prepare xs tape dep k p s di ki base
  obtain ⟨b,eb,hb⟩ := EMValidationScan.run xs tape a dep k p e rfl ((ha.low 0 (by decide)).trans di)
    ((ha.low 1 (by decide)).trans ki) ha.pc ha.zptr ha.mptr ha.zero ha.mass
  have b1p : b.ints (ptr 1)=a.ints (ptr 1) := hb.ints _ ⟨by decide,by decide,by decide,fun j _ => ptr_ne_counter 1 j⟩
  have b1 : readR b 1=1 := by
    change b.reals (b.ints (ptr 1))=1; rw [b1p,ha.optr,hb.mem _ (by omega)]
    simpa [readR,realReg,ha.optr] using ha.one
  obtain ⟨c,ec,cr,ci,cf⟩ := EMValidationRow.guard xs tape b dep 21 1 true
  have creg (l : ℕ) : readR c l=readR b l := by
    change c.reals (c.ints (ptr l))=_; rw [ci _ (by unfold ptr; omega),cr]; rfl
  obtain ⟨t,et,tr,ti,tf⟩ := EMValidationRow.guard xs tape c dep 1 21 true
  have inside (i : ℕ) (hi : i<k) : row p d i+1+d<e := by
    have h := Nat.mul_le_mul_right (d+2) hi
    rw [Nat.succ_mul] at h; dsimp [e,row]; omega
  have vals (i : Fin k) : a.reals (row p d i)=s.reals (row p d i) := ha.mem _ (by have := inside i i.isLt; omega)
  have mass : readR b 21=∑ i∈Finset.range k,s.reals (row p d i) := by
    rw [hb.sum]; apply Finset.sum_congr rfl; intro j hj; exact vals ⟨j,Finset.mem_range.mp hj⟩
  have good (i : ℕ) (hi : i<k) : EMValidationScan.Good a.reals p d i ↔ EMValidationScan.Good s.reals p d i := by
    have h := inside i hi; unfold EMValidationScan.Good; rw [ha.mem _ (by omega),ha.mem _ h]
  have flag : t.ints 10=0 ↔ s.ints 10=0 ∧ Valid s.reals p k d := by
    rw [tf,cf,creg 1,creg 21,b1,hb.flag,ha.low 10 (by decide),mass]
    simp only [EMValidationRow.Pass,if_true] 
    constructor
    · rintro ⟨⟨⟨old,all⟩,le⟩,ge⟩; exact ⟨old,le_antisymm le ge,fun j hj => (good j hj).mp (all j hj)⟩
    · rintro ⟨old,eq,all⟩; exact ⟨⟨⟨old,fun j hj => (good j hj).mpr (all j hj)⟩,eq.le⟩,eq.ge⟩
  have seqC : Runs xs tape (many checks) dep b t := ec.seq (et.seq (Runs.done t dep))
  have seqB : Runs xs tape (many [.bounded .comps EMValidationRow.code]) dep a b := eb.seq (Runs.done b dep)
  refine ⟨t,(ea.manyAppend seqB).manyAppend seqC,flag,?_,?_⟩
  · intro j h h10
    have safe : EMValidationScan.Safe dep j := ⟨h10,by unfold ptr; omega,by unfold ptr; omega,fun l _ => by unfold counter; omega⟩
    exact (ti j h10).trans ((ci j h10).trans ((hb.ints j safe).trans (ha.low j h)))
  · intro j h; exact (congrFun tr j).trans ((congrFun cr j).trans ((hb.mem j (by dsimp [e]; omega)).trans (ha.mem j h)))

theorem noReads (N : Bound → ℕ) : code.reads N=0 := by
  simp [code,checks,EMValidationLayout.ops,EMInitControl.advanceRows,EMInitControl.next,
    EMValidationRow.code,EMValidationRow.check,MachineEMLayout.scalePointer,MachineEMLayout.advanceByDimension,
    many,Block.reads,Op.reads]

theorem cost (d : ℕ) (N : Bound → ℕ) : code.cost d N ≤ 100000*(1+d+N .dim+N .comps)^4 := by
  simp [code,checks,EMValidationLayout.ops,EMInitControl.advanceRows,EMInitControl.next,
    EMValidationRow.code,EMValidationRow.check,MachineEMLayout.scalePointer,MachineEMLayout.advanceByDimension,
    many,Block.cost]
  ring_nf
  omega

/-- A single validated exit always emits a proper mixture. If the unflagged
buffer already represents any proper mixture, all of its words are preserved. -/
theorem serialize (xs : List Bool) (tape : Tape d n) (s : State) (dep k p : ℕ) (hk : 0<k)
    (di : s.ints 0=d) (ki : s.ints 1=k) (base : s.ints 9=p) (length : s.ints 8=k*(d+2)) (cap : s.samples≤n) :
    ∃ t c, Executes xs tape (.seq (code.compile dep) MachineBuffer.finish) s t c ∧
      c≤100000*(1+d+d+k)^4+40*(k*(d+2))+40*d+104+(k-1)*(72+40*d) ∧
      (∃ q : Parameters k d,t.outputRev=q.words.reverse++s.outputRev) ∧
      (∀ q : Parameters k d,s.ints 10=0 → Params s p q → t.outputRev=q.words.reverse++s.outputRev) := by
  obtain ⟨u,⟨c,ex⟩,h⟩ := execute xs tape s dep k p di ki base
  have cap' : s.samples+code.reads (fun b => s.ints b.reg)≤n := by rwa [noReads,Nat.add_zero]
  obtain ⟨bc,_,fr,_⟩ := MachineEMTrace.resources xs tape code dep _ s u c (fun _ => rfl) cap' ex
  have time : c≤100000*(1+d+d+k)^4 := bc.trans (by simpa only [Bound.reg,di,ki] using cost d (fun b => s.ints b.reg))
  have store (q : Parameters k d) (par : Params s p q) : MachineBuffer.words u.reals p (k*(d+2))=q.words :=
    (par.move (fun j _ hi => h.mem j hi)).serial
  by_cases zero : u.ints 10=0
  · obtain ⟨w,ew,words⟩ := MachineBuffer.finishSuccess xs tape u zero
    obtain ⟨q,par⟩ := (valid_iff s p k d).mp (h.flag.mp zero).2
    have size := (h.low 8 (by decide) (by decide)).trans length
    rw [size,h.low 9 (by decide) (by decide),base,fr.output] at words
    exact ⟨w,_,ex.seq ew,by rw [size]; omega,⟨q,by rwa [store q par] at words⟩,
      fun q' _ par' => by rwa [store q' par'] at words⟩
  · obtain ⟨w,ew,words⟩ := MachineBuffer.finishFailure xs tape u k hk
      ((h.low 0 (by decide) (by decide)).trans di) ((h.low 1 (by decide) (by decide)).trans ki) zero
    exact ⟨w,_,ex.seq ew,by omega,⟨_,by rwa [fr.output] at words⟩,fun q old par =>
      False.elim (zero (h.flag.mpr ⟨old,(valid_iff s p k d).mpr ⟨q,par⟩⟩))⟩

end SeparatedGMM.EMOutputValidation
