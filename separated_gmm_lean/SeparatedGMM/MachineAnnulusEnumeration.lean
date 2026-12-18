import SeparatedGMM.MachineAnnulusTableStep
import SeparatedGMM.MachineNatural

/-! The machine traverses every observed distance and every seed. The final
arrays contain exactly the nodes and pass/cardinality values used by the
maximality query, including repeated nodes from ties. -/
namespace SeparatedGMM.MachineAnnulusEnumeration
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusTable

def roots := countdown 410 MachineAnnulusRecord.command
def setup : List Assignment := [.copy 410 407,.copy 411 405]
def one := Stmt.seq (assignments setup) (.seq roots (.prim (.inc 409) rfl))
def all := countdown 412 one
def command := Stmt.seq (MachineNatural.mul 412 407 407 413 414) (.seq (.prim (.icopy 409 408) rfl) all)
def rowBudget (m : ℕ) := (MachineAnnulusRecord.budget m+24)*m+32
def budget (m : ℕ) := (40+32*m)*m+24+8+(rowBudget m+24)*(m*m)+8

private theorem restate {m E} [PseudoMetricSpace E] {L : Layout m} {X : Fin m → E} {w i j v : ℕ}
    {s z : State} (st : Status L X w s z i) (reg : 409≤j ∧ j≤414) : Status L X w s (setI z j v) i := by
  apply st.rebase (u:=setI z j v) _ rfl ⟨rfl,rfl,rfl,rfl⟩
  intro l hl
  simp at hl
  simp [setI,write,show l≠j by rcases hl with h|h|h <;> simp_all <;> omega]

private theorem rootsExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n)
    (L : Layout m) (X : Fin m → E) (w : ℕ) (s z : State) (h : Fin (m*m))
    (st : Status L X w s z (h.val*m)) (rad : z.ints 409=L.mat+h) (seed : z.ints 411=L.old)
    (len : z.ints 410=m) :
    ∃ t c, Executes xs tape roots z t c ∧ c≤(MachineAnnulusRecord.budget m+24)*m+8 ∧
      Status L X w s t ((h.val+1)*m) ∧ t.ints 409=L.mat+h ∧ t.ints 412=z.ints 412 := by
  let I (i : ℕ) (a : State) := Status L X w s a (h.val*m+i) ∧ a.ints 409=L.mat+h ∧
    a.ints 411=L.old+i ∧ a.ints 412=z.ints 412
  have beg : I 0 z := ⟨by simpa using st,rad,by simpa using seed,rfl⟩
  have iter (i : ℕ) (hi : i<m) (a : State) (inv : I i a) (_ : a.ints 410=m-i) :
      ∃ t c, Executes xs tape MachineAnnulusRecord.command (setI a 410 (m-(i+1))) t c ∧
        c≤MachineAnnulusRecord.budget m ∧ I (i+1) t ∧ t.ints 410=m-(i+1) := by
    let b := setI a 410 (m-(i+1))
    let x : Fin m := ⟨i,hi⟩
    have st' : Status L X w s b (encode h x).val := by rw [value]; exact restate inv.1 (by decide)
    obtain ⟨t,c,ex,cap,st_,nx,ra,no_,ou⟩ := extend xs tape L X w s b h x st' inv.2.1 inv.2.2.1
    rw [value] at st_
    exact ⟨t,c,ex,cap,⟨by simpa [x,Nat.add_assoc] using st_,ra.trans inv.2.1,
      by rw [nx]; change a.ints 411+1=_; rw [inv.2.2.1]; omega,ou.trans inv.2.2.2⟩,
      by simpa [b,setI,write] using no_⟩
  obtain ⟨t,c,run,cap,⟨st',r,_,u⟩,_⟩ := boundedLoop xs tape MachineAnnulusRecord.command 410 m
    (MachineAnnulusRecord.budget m) I iter 0 (by omega) z beg (by simpa using len)
  exact ⟨t,c,run,by simpa using cap,by simpa [Nat.succ_mul] using st',r,u⟩

private theorem oneExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n)
    (L : Layout m) (X : Fin m → E) (w : ℕ) (s z : State) (h : Fin (m*m))
    (st : Status L X w s z (h.val*m)) (rad : z.ints 409=L.mat+h) :
    ∃ t c, Executes xs tape one z t c ∧ c≤rowBudget m ∧ Status L X w s t ((h.val+1)*m) ∧
      t.ints 409=L.mat+(h.val+1) ∧ t.ints 412=z.ints 412 := by
  let a := assigned z setup
  have st' : Status L X w s a (h.val*m) := by
    apply st.rebase (u:=a) _ rfl ⟨rfl,rfl,rfl,rfl⟩
    intro j hj
    simp at hj
    simp [a,setup,assigned,Assignment.act,setI,write,show j≠410 by omega,show j≠411 by omega]
  obtain ⟨b,c,ex,cap,sb,ra,cnt⟩ := rootsExec xs tape L X w s a h st' rad st.data_.old st.data_.count
  let t := setI b 409 (b.ints 409+1)
  have inc_ : Executes xs tape (.prim (.inc 409) rfl) b t 8 := .prim rfl
  exact ⟨t,16+(c+8),(assignmentsExec xs tape setup z).seq (ex.seq inc_),by unfold rowBudget; omega,
    restate sb (by decide),by change b.ints 409+1=_; omega,cnt⟩

/-- A single fixed program materializes every candidate triple, requiring only
the observed metric matrix, the public weight factor and disjoint scratch arrays. -/
theorem execute {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (L : Layout m)
    (X : Fin m → E) (w : ℕ) (s : State) (input : Inputs L X w s)
    (maskPtr : s.ints 401=L.masks) (card : s.ints 402=L.cards) (pass : s.ints 403=L.flags) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧ Status L X w s t (count m) := by
  obtain ⟨a,mul_,square,regs,data_⟩ := MachineNatural.mulExec xs tape 412 407 407 413 414 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [input.count] at mul_ square
  let b := setI a 409 (a.ints 408)
  have bind_ : Executes xs tape (.prim (.icopy 409 408) rfl) a b 8 := .prim rfl
  have start := Status.start input maskPtr card pass
  have sa : Status L X w s a 0 := by
    apply start.rebase _ data_.1 ⟨data_.2.2.1,data_.2.2.2.1,data_.2.1,data_.2.2.2.2⟩
    intro j hj; simp at hj; apply regs <;> omega
  have sb : Status L X w s b 0 := restate sa (by decide)
  let I (i : ℕ) (t : State) := Status L X w s t (i*m) ∧ t.ints 409=L.mat+i
  have beg : I 0 b := ⟨by simpa using sb,by change a.ints 408=L.mat+0; simpa using sa.data_.mat⟩
  have iter (i : ℕ) (hi : i<m*m) (z : State) (inv : I i z) (_ : z.ints 412=m*m-i) :
      ∃ t c, Executes xs tape one (setI z 412 (m*m-(i+1))) t c ∧ c≤rowBudget m ∧ I (i+1) t ∧
        t.ints 412=m*m-(i+1) := by
    let h : Fin (m*m) := ⟨i,hi⟩
    let a := setI z 412 (m*m-(i+1))
    obtain ⟨t,c,ex,cap,st_,ra,ct⟩ := oneExec xs tape L X w s a h (restate inv.1 (by decide)) inv.2
    exact ⟨t,c,ex,cap,⟨st_,ra⟩,by simpa [a,setI,write] using ct⟩
  obtain ⟨t,c,ex,cap,⟨st_,_⟩,_⟩ := boundedLoop xs tape one 412 (m*m) (rowBudget m) I iter 0 (by omega) b beg
    (by change a.ints 412=m*m-0; simpa using square)
  simp only [Nat.sub_zero] at cap
  exact ⟨t,((40+32*m)*m+24)+(8+c),mul_.seq (bind_.seq ex),by unfold budget; omega,st_⟩

end SeparatedGMM.MachineAnnulusEnumeration
