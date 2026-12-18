import SeparatedGMM.MachineConjugateSlice

/-! Copy one selected Jacobi column into the dense coefficient slab. Each
signal coordinate has K destination slots and only h active source entries;
the K-h padding entries retain their zero initialization. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachinePackColumn
open Machine MachineInput MachineOutput MachineCompiler MachineSigns MachineGaussianBatch MachineTensorRow

def setup : List Assignment := [.copy 50 70,.copy 51 70,.inc 51,.copy 52 71,.copy 53 71,.inc 53,
  .copy 54 72,.copy 55 73,.const 57 0]
def after : List Assignment := [.copy 70 50,.copy 71 52]
def body := Stmt.seq (assignments setup) (.seq MachineConjugateSlice.code (.seq (assignments after) (MachineNatural.add 71 74 76)))
def code := countdown 75 body
def per (h K step : ℕ) := 72+((32*step+104)*h+8)+16+(32*(2*(K-h))+16)

structure Bank (s : State) (S D h K span : ℕ) : Prop where
  src : s.ints 70=S
  dst : s.ints 71=D
  step : s.ints 72=span
  height : s.ints 73=h
  pad : s.ints 74=2*(K-h)

structure Moved (s t : State) (S D r h K span : ℕ) : Prop where
  bank : Bank t (S+r*h*span) (D+2*(r*K)) h K span
  regs : ∀ j,j<50 → t.ints j=s.ints j
  reals : ∀ j,j<D ∨ D+2*(r*K)≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem one {d n} (xs : List Bool) (tape : Tape d n) (s : State) (S D h K span : ℕ)
    (bank : Bank s S D h K span) (hh : h≤K) (dz : 0<D) (z : s.reals 0=0)
    (safe : ∀ i : Fin h,S+i*span+1<D) :
    ∃ t, Executes xs tape body s t (per h K span) ∧ Moved s t S D 1 h K span ∧ t.ints 75=s.ints 75 ∧
      (∀ i : Fin h,cell t D i=conj (atCell s (S+i*span))) ∧
      (∀ j, D+2*h≤j → t.reals j=s.reals j) := by
  let a := assigned s setup
  have ai (j : ℕ) (lim : j<50 ∨ 57<j) : a.ints j=s.ints j := by
    have ne (i : ℕ) (lo : 50 ≤ i) (hi : i≤57) : j≠i := by omega
    simp [a,setup,assigned,Assignment.act,setI,write,ne 50 (by decide) (by decide),ne 51 (by decide) (by decide),
      ne 52 (by decide) (by decide),ne 53 (by decide) (by decide),ne 54 (by decide) (by decide),ne 55 (by decide) (by decide),
      ne 57 (by decide) (by decide)]
  have ab : MachineConjugateSlice.Bank a S D span := by constructor <;> simp [a,setup,assigned,Assignment.act,setI,write,bank.src,bank.dst,bank.step]
  have ac : a.ints 55=h := by simpa [a,setup,assigned,Assignment.act,setI,write] using bank.height
  obtain ⟨b,run,out,f⟩ := MachineConjugateSlice.execute xs tape h a S D span ab ac z dz safe
  let c := assigned b after
  have cd := assignedData after b
  have bi (j : ℕ) (hj : j<50 ∨ 57<j) := (f.regs j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (ai j hj)
  have ci (j : ℕ) (hj : j<50 ∨ 57<j) (h70 : j≠70) (h71 : j≠71) : c.ints j=s.ints j := by simp [c,after,assigned,Assignment.act,setI,write,h70,h71,bi j hj]
  obtain ⟨t,add_,v,ti,td⟩ := MachineNatural.addExec xs tape 71 74 76 c (by decide)
  have gap := (ci 74 (by decide) (by decide) (by decide)).trans bank.pad
  rw [gap] at add_ v
  have cr : c.ints 71=D+2*h := by simpa [c,after,assigned,Assignment.act,setI,write] using f.bank.dr
  have cs : c.ints 70=S+h*span := by simpa [c,after,assigned,Assignment.act,setI,write] using f.bank.sr
  have tk (j : ℕ) (hj : j<50 ∨ 57<j) (h70 : j≠70) (h71 : j≠71) (h76 : j≠76) := (ti j h76 h71).trans (ci j hj h70 h71)
  have full : t.reals=b.reals := td.1.trans cd.1
  refine ⟨t,?_,⟨?_,fun j hj=>tk j (Or.inl hj) (by omega) (by omega) (by omega),
    fun j out=>(congrFun full j).trans (f.reals j (by simp only [one_mul] at out; omega)),
    td.2.2.1.trans (cd.2.2.1.trans f.samples),td.2.2.2.1.trans (cd.2.2.2.1.trans f.coins),
    td.2.2.2.2.trans (cd.2.2.2.2.trans f.output)⟩,tk _ (by decide) (by decide) (by decide) (by decide),?_,
    fun j high=>(congrFun full j).trans (f.reals j (Or.inr high))⟩
  · convert (assignmentsExec xs tape setup s).seq (run.seq ((assignmentsExec xs tape after b).seq add_)) using 1
    unfold per; change _=8*9+(_+(8*2+_)); omega
  · constructor
    · simp [ti 70 (by decide) (by decide),cs]
    · rw [v,cr]; simp; omega
    · exact (tk _ (by decide) (by decide) (by decide) (by decide)).trans bank.step
    · exact (tk _ (by decide) (by decide) (by decide) (by decide)).trans bank.height
    · exact (tk _ (by decide) (by decide) (by decide) (by decide)).trans bank.pad
  · intro i; unfold cell atCell; rw [full]; exact out i

def slab {r h} (s t : State) (S D K span : ℕ) := ∀ (i : Fin r) (k : Fin K),
    cell t D (i.val*K+k.val)=if k.val<h then conj (atCell s (S+(i.val*h+k.val)*span)) else cell s D (i.val*K+k.val)

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (r : ℕ) (s : State) (S D h K span : ℕ)
    (bank : Bank s S D h K span) (cnt : s.ints 75=r) (hh : h≤K) (dz : 0<D) (z : s.reals 0=0)
    (safe : ∀ (i : Fin r) (k : Fin h), S+(i.val*h+k.val)*span+1<D) :
    ∃ t, Executes xs tape code s t ((per h K span+24)*r+8) ∧
      slab (r:=r) (h:=h) s t S D K span ∧ Moved s t S D r h K span := by
  induction r generalizing s S D with
  | zero=>exact ⟨s,.untilDone (s:=s) (g:=.zero 75) cnt,fun i=>Fin.elim0 i,
      ⟨by simpa using bank,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  | succ r ih=>
    let a := setI s 75 r
    have ai (j : ℕ) (hj : j≠75) : a.ints j=s.ints j := by simp [a,setI,write,hj]
    have ab : Bank a S D h K span := by cases bank; constructor <;> rw [ai _ (by decide)] <;> assumption
    have dec_ : Executes xs tape (.prim (.dec 75) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    obtain ⟨b,first,f,bc,head,pad⟩ := one xs tape a S D h K span ab hh dz z (by intro k; simpa using safe 0 k)
    have sp (i k : ℕ) : S+h*span+(i*h+k)*span=S+((i+1)*h+k)*span := by ring
    have dp (i k : ℕ) : D+2*K+2*(i*K+k)=D+2*((i+1)*K+k) := by ring
    have cut (i : Fin r) (k : Fin h) : S+h*span+(i.val*h+k.val)*span+1<D+2*K := by
      rw [sp]; have := safe i.succ k; change S+((i.val+1)*h+k.val)*span+1<D at this; omega
    obtain ⟨t,tail,out,g⟩ := ih b (S+h*span) (D+2*K) (by simpa using f.bank) (by simpa [a,setI,write] using bc)
      (by omega) ((f.reals _ (Or.inl dz)).trans z) cut
    have nz : ¬(Guard.zero 75).holds s := by change s.ints 75≠0; omega
    refine ⟨t,?_,?_,⟨?_,fun j hj=>(g.regs j hj).trans ((f.regs j hj).trans (ai j (by omega))),?_,
      g.samples.trans f.samples,g.coins.trans f.coins,g.output.trans f.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq first) tail using 1; ring
    · intro i k
      refine Fin.cases ?_ (fun q=>?_) i
      · simp only [Fin.val_zero,zero_mul,zero_add]
        have unchanged : cell t D k=cell b D k := by unfold cell atCell; rw [g.reals _ (Or.inl (by omega)),g.reals _ (Or.inl (by omega))]
        rw [unchanged]
        by_cases act : k.val<h
        · exact (head ⟨k,act⟩).trans (by simp [act]; rfl)
        · rw [if_neg act]; unfold cell atCell; rw [pad _ (by omega),pad _ (by omega)]; rfl
      · have current := out q k
        unfold cell at current ⊢
        rw [dp,sp] at current
        change atCell t (D+2*((q.val+1)*K+k.val))=_
        rw [current]
        by_cases act : k.val<h
        · rw [if_pos act,if_pos act]
          have lim := safe q.succ ⟨k,act⟩
          change S+((q.val+1)*h+k.val)*span+1<D at lim
          unfold atCell
          rw [f.reals _ (Or.inl (by omega)),f.reals _ (Or.inl (by omega))]; rfl
        · rw [if_neg act,if_neg act]
          unfold atCell
          have lower : D+2*K≤D+2*((q.val+1)*K+k.val) := by rw [←dp]; omega
          rw [f.reals _ (Or.inr (by simpa using lower)),f.reals _ (Or.inr (by simp; omega))]; rfl
    · convert g.bank using 1 <;> ring
    · intro j out; rw [Nat.succ_mul r K] at out
      exact (g.reals _ (by omega)).trans (f.reals _ (by simp only [one_mul]; omega))

end SeparatedGMM.MachinePackColumn
