import SeparatedGMM.MachineAnnulusCandidate

/-! Save the active membership mask, its size and its annulus decision into
the three observation-derived arrays used by the maximality scan. -/
namespace SeparatedGMM.MachineAnnulusPack
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness
open scoped BigOperators

def step := Stmt.seq (.prim (.copy 401 400) rfl) (.seq (.prim (.add 402 402 400) rfl)
  (assignments [.inc 400,.inc 401]))
def fold := countdown 404 step

structure Frame (s t : State) (l : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  src : t.ints 400=s.ints 400+l
  dst : t.ints 401=s.ints 401+l
  regs : ∀ j, j≠400 → j≠401 → j≠404 → t.ints j=s.ints j
  memory : ∀ z, z≠s.ints 402 → (z<s.ints 401 ∨ s.ints 401+l≤z) → t.reals z=s.reals z

theorem foldExec {d n l} (xs : List Bool) (tape : Tape d n) (s : State) (v : Fin l → ℝ)
    (src : s.ints 400+l≤s.ints 401) (dst : s.ints 401+l≤s.ints 402)
    (count : s.ints 404=l) (vals : ∀ i : Fin l, s.reals (s.ints 400+i)=v i) :
    ∃ t, Executes xs tape fold s t (56*l+8) ∧
      (∀ i : Fin l, t.reals (s.ints 401+i)=v i) ∧
      t.reals (s.ints 402)=s.reals (s.ints 402)+∑ i,v i ∧ Frame s t l := by
  induction l generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 404) count,fun i=>i.elim0,by simp,⟨⟨rfl,rfl,rfl,rfl⟩,
      by simp,by simp,fun _ _ _ _=>rfl,fun _ _ _=>rfl⟩⟩
  | succ l ih =>
    let a := setI s 404 l
    let b := setR a 401 (realReg a 400)
    let c := setR b 402 (realReg b 402+realReg b 400)
    let e := assigned c [.inc 400,.inc 401]
    have dec_ : Executes xs tape (.prim (.dec 404) rfl) s a 8 := by
      apply Executes.prim; simp [a,Machine.step,place,setI,count]
    have mark : Executes xs tape (.prim (.copy 401 400) rfl) a b 8 := .prim rfl
    have add : Executes xs tape (.prim (.add 402 402 400) rfl) b c 8 := .prim rfl
    have ei (j : ℕ) (p : j≠400) (q : j≠401) (r : j≠404) : e.ints j=s.ints j := by
      simp [e,c,b,a,assigned,Assignment.act,setI,setR,write,p,q,r]
    have sp : e.ints 400=s.ints 400+1 := rfl
    have dp : e.ints 401=s.ints 401+1 := rfl
    have ap : e.ints 402=s.ints 402 := rfl
    have er (z : ℕ) (p : z≠s.ints 401) (q : z≠s.ints 402) : e.reals z=s.reals z := by
      change write (write s.reals (s.ints 401) _) (s.ints 402) _ z=s.reals z
      simp [write,p,q]
    have v0 : s.reals (s.ints 400)=v 0 := by simpa using vals 0
    have sum0 : e.reals (s.ints 402)=s.reals (s.ints 402)+v 0 := by
      change write b.reals (s.ints 402) (b.reals (s.ints 402)+b.reals (s.ints 400)) (s.ints 402)=_
      simp only [write]
      change write s.reals (s.ints 401) _ (s.ints 402)+write s.reals (s.ints 401) _ (s.ints 400)=_
      simp [write,show s.ints 402≠s.ints 401 by omega,show s.ints 400≠s.ints 401 by omega,v0]
    obtain ⟨t,tail,packed,total,fr⟩ := ih e (fun i=>v i.succ) (by omega) (by omega) rfl
      (fun i=>by rw [sp,er _ (by have := i.isLt; omega) (by have := i.isLt; omega)]
                 simpa +arith using vals i.succ)
    have nz : ¬(Guard.zero 404).holds s := by change s.ints 404≠0; omega
    refine ⟨t,?_,?_,?_,⟨⟨fr.samples,fr.coins,fr.inputPos,fr.output⟩,?_,?_,?_,?_⟩⟩
    · convert Executes.untilIter nz (dec_.seq (mark.seq (add.seq (assignmentsExec xs tape [.inc 400,.inc 401] c)))) tail using 1
      change _=8+(8+(8+(8+16)))+8+(56*l+8); omega
    · intro i; refine Fin.cases ?_ (fun k=>?_) i
      · simp only [Fin.val_zero,Nat.add_zero]
        rw [fr.memory _ (by omega) (Or.inl (by omega))]
        change write (write s.reals (s.ints 401) (s.reals (s.ints 400))) (s.ints 402) _ (s.ints 401)=_
        simp [write,show s.ints 401≠s.ints 402 by omega,v0]
      · simpa +arith [dp] using packed k
    · rw [←ap,total,ap,sum0,Fin.sum_univ_succ]; ring
    · rw [fr.src,sp]; omega
    · rw [fr.dst,dp]; omega
    · intro j p q r; exact (fr.regs j p q r).trans (ei j p q r)
    · intro z p q; exact (fr.memory z (by omega) (by omega)).trans (er z (by omega) p)

def savePass := Stmt.branch (.zero 360) (.prim (.literal 403 1) rfl) (.prim (.literal 403 0) rfl)
def setup : List Assignment := [.copy 400 367,.copy 404 356]
def command := Stmt.seq (assignments setup) (.seq (.prim (.literal 402 0) rfl) (.seq fold savePass))

theorem packExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (U : Finset (Fin m)) (pass : Prop)
    [Decidable pass] (count : s.ints 356=m) (src : s.ints 367+m≤s.ints 401)
    (dst : s.ints 401+m≤s.ints 402) (apart : s.ints 402<s.ints 403)
    (vals : ∀ i : Fin m, s.reals (s.ints 367+i)=mask U i) (ok : s.ints 360=0 ↔ pass) :
    ∃ t c, Executes xs tape command s t c ∧ c≤56*m+56 ∧
      (∀ i : Fin m, t.reals (s.ints 401+i)=mask U i) ∧ t.reals (s.ints 402)=U.card ∧
      t.reals (s.ints 403)=(if pass then 1 else 0) ∧ t.ints 401=s.ints 401+m ∧
      (∀ j, j≠400 → j≠401 → j≠404 → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t ∧
      (∀ z, z≠s.ints 402 → z≠s.ints 403 → (z<s.ints 401 ∨ s.ints 401+m≤z) → t.reals z=s.reals z) := by
  let a := assigned s setup
  let b := setR a 402 0
  have zero : Executes xs tape (.prim (.literal 402 0) rfl) a b 8 := by
    apply Executes.prim; simp [b,Machine.step,place,setR]
  have bk (j : ℕ) (p : j≠400) (q : j≠404) : b.ints j=s.ints j := by
    simp [b,a,setup,assigned,Assignment.act,setI,setR,write,p,q]
  have br (z : ℕ) (ne : z≠s.ints 402) : b.reals z=s.reals z := by
    change write s.reals (s.ints 402) 0 z=_; simp [write,ne]
  obtain ⟨e,ex,table,total,fr⟩ := foldExec xs tape b (mask U) src dst count
    (fun i=>by change b.reals (s.ints 367+i)=_; rw [br _ (by have := i.isLt; omega),vals])
  have ep : e.ints 403=s.ints 403 := fr.regs 403 (by decide) (by decide) (by decide)
  have ej : e.ints 360=s.ints 360 := fr.regs 360 (by decide) (by decide) (by decide)
  let v : ℚ := if pass then 1 else 0
  let t := setR e 403 v
  have flag : ∃ c, Executes xs tape savePass e t c ∧ c≤24 := by
    by_cases yes : pass
    · refine ⟨16,.yes (p:=8) (g:=.zero 360) (s:=e) (ej.trans (ok.mpr yes)) ?_,by decide⟩
      apply Executes.prim; simp [t,v,Machine.step,place,setR,yes]
    · refine ⟨24,.no (p:=8) (g:=.zero 360) (s:=e) (fun hz=>yes (ok.mp (ej ▸ hz))) ?_,by decide⟩
      apply Executes.prim; simp [t,v,Machine.step,place,setR,yes]
  obtain ⟨c,save,cap⟩ := flag
  have tr (z : ℕ) (ne : z≠s.ints 403) : t.reals z=e.reals z := by simp [t,setR,ep,write,ne]
  refine ⟨t,16+(8+(56*m+8+c)),(assignmentsExec xs tape setup s).seq (zero.seq (ex.seq save)),by omega,?_,?_,?_,
    fr.dst,fun j p q r=>(fr.regs j p q r).trans (bk j p r),⟨fr.samples,fr.coins,fr.inputPos,fr.output⟩,?_⟩
  · intro i; rw [tr _ (by have := i.isLt; omega)]; exact table i
  · rw [tr _ (by omega)]
    change e.reals (b.ints 402)=_; rw [total,maskSum]
    change write s.reals (s.ints 402) 0 (s.ints 402)+(U.card:ℝ)=_; simp [write]
  · simp [t,v,setR,ep,write]; split <;> simp_all
  · intro z p q rr; exact (tr _ q).trans ((fr.memory z p rr).trans (br z p))

end SeparatedGMM.MachineAnnulusPack
