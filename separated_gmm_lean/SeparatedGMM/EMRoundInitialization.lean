import SeparatedGMM.EMRoundStart
import SeparatedGMM.MachineEMProgram

/-! Exact prefix of every accepted EM batch, including both equality tests
for the sum of the old weights. -/
namespace SeparatedGMM.EMRoundInitialization
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
open MachineEMLayout (Params)
variable {k d n : ℕ}
def checks := [Block.le 21 1 .skip (.op .fail),Block.le 1 21 .skip (.op .fail)]
def code := many (EMRoundStart.ops++[Block.bounded .comps EMInitMinCell.code]++checks)
theorem same : code=MachineEMProgram.initializeRound := rfl

structure Ready (dep p m : ℕ) (s t : State) (q : Parameters k d) (hk : 0<k) : Prop where
  ints : ∀ j,EMRoundStart.Safe dep j → t.ints j=s.ints j
  fixedP : Fixed t
  one : readR t 1=1
  sum : readR t 21=1
  minimum : readR t 4=EMSampling.minimum q hk
  parameters : Params t p q
  zeros : ∀ j,m≤j → j<m+k*(d+2) → t.reals j=0
  mem : ∀ j,j≠1 → j≠4 → j≠21 → (j<m ∨ m+k*(d+2)≤j) → t.reals j=s.reals j

theorem execute (xs : List Bool) (tape : Tape d n) (dep p m : ℕ) (s : State) (q : Parameters k d)
    (f : Fixed s) (hz : readR s 0=0) (di : s.ints 0=d) (ki : s.ints 1=k) (pc : s.ints (ptr 40)=p)
    (mc : s.ints (ptr 41)=m) (hp : 22<p) (hm : 22<m) (hk : 0<k)
    (apart : p+k*(d+2)≤m ∨ m+k*(d+2)≤p) (par : Params s p q) (wp : ∀ i,0<q.weight i) :
    ∃ t,Runs xs tape MachineEMProgram.initializeRound dep s t ∧ Ready dep p m s t q hk := by
  obtain ⟨a,ea,ha⟩ := EMRoundStart.execute xs tape dep p m s q f di ki pc mc hp hm hk apart par
  have af : Fixed a := fun j hj => (ha.ints _ (EMRoundStart.scalar hj)).trans (f j hj)
  have ap : Params a p q := par.move (fun j lo hi => ha.mem j (by omega) (by omega) (by omega) (by omega))
  have az : readR a 0=0 := by
    change a.reals (a.ints (ptr 0))=0
    rw [af 0 (by decide),ha.mem 0 (by decide) (by decide) (by decide) (by omega)]
    simpa [readR,realReg,f 0 (by decide)] using hz
  obtain ⟨u,eu,total,min_,ui,ur⟩ := EMInitMinScan.scan xs tape dep p a q af az
    ((ha.ints 0 (EMRoundStart.low (by decide))).trans di) ((ha.ints 1 (EMRoundStart.low (by decide))).trans ki)
    ha.pc hp hk ap wp ha.sum0 ha.min0
  have iagree (j : ℕ) (h : EMRoundStart.Safe dep j) : u.ints j=s.ints j :=
    (ui j ⟨h.1,h.2.2.1,h.2.2.2⟩).trans (ha.ints j h)
  have uf : Fixed u := fun j hj => (iagree _ (EMRoundStart.scalar hj)).trans (f j hj)
  have uone : readR u 1=1 := by
    change u.reals (u.ints (ptr 1))=1; rw [uf 1 (by decide),ur 1 (by decide) (by decide)]
    simpa [readR,realReg,af 1 (by decide)] using ha.one
  have check (j l : ℕ) (le : readR u j≤readR u l) :
      Runs xs tape (.le j l .skip (.op .fail)) dep u u := ⟨_,.yes (g:=.le (ptr j) (ptr l)) le (.skip _)⟩
  have yes := (check 21 1 (by rw [total,uone])).seq ((check 1 21 (by rw [total,uone])).seq (Runs.done u dep))
  have exe : Runs xs tape code dep s u :=
    (ea.manyAppend (show Runs xs tape (many [.bounded .comps EMInitMinCell.code]) dep a u from eu.seq (Runs.done u dep))).manyAppend yes
  refine ⟨u,same ▸ exe,iagree,uf,uone,total,min_,ap.move (fun j lo _ => ur _ (by omega) (by omega)),?_,?_⟩
  · intro j lo hi; rw [ur _ (by omega) (by omega),ha.zeros j lo hi]
  · intro j h1 h4 h21 ho; exact (ur j h4 h21).trans (ha.mem j h1 h4 h21 ho)

end SeparatedGMM.EMRoundInitialization
