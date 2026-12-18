import SeparatedGMM.MachineAnnulusPrefix
import SeparatedGMM.MachineNatural

/-! Convert an observed winning index to the physical row address, then
inspect its preceding membership bits. -/
namespace SeparatedGMM.MachineAnnulusLocate
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusPrefix

def locate := Stmt.seq (MachineNatural.mul 420 396 434 428 429)
  (.seq (.prim (.icopy 417 430) rfl) (MachineNatural.add 417 420 428))

theorem locateExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t c, Executes xs tape locate s t c ∧ c≤(40+64*s.ints 434)*s.ints 396+48 ∧
      t.ints 417=s.ints 430+s.ints 396*s.ints 434 ∧
      (∀ j, j≠417 → j≠420 → j≠428 → j≠429 → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  obtain ⟨a,ex,off,keep,fr⟩ := MachineNatural.mulExec xs tape 420 396 434 428 429 s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let b := setI a 417 (a.ints 430)
  have copy_ : Executes xs tape (.prim (.icopy 417 430) rfl) a b 8 := .prim rfl
  obtain ⟨t,ex',ptr,regs,fr'⟩ := MachineNatural.addExec xs tape 417 420 428 b (by decide)
  have bo : b.ints 420=s.ints 396*s.ints 434 := off
  have bp : b.ints 417=s.ints 430 := keep 430 (by decide) (by decide) (by decide)
  rw [bo] at ex' ptr
  refine ⟨t,_,ex.seq (copy_.seq ex'),by ring_nf; omega,by rwa [bp] at ptr,?_,fr.trans (show MachineNatural.SameData a t from fr')⟩
  · intro j p q r v; rw [regs j r p]; simp [b,setI,write,p,keep _ q r v]

def firstFlag := Stmt.branch (.le 419 427) (.prim (.iconst 425 1) rfl) (.prim (.iconst 425 0) rfl)
def command := Stmt.seq locate (.seq MachineAnnulusPrefix.command firstFlag)

theorem flagExec {d n m N} (xs : List Bool) (tape : Tape d n) (s : State) (U : Finset (Fin m))
    (ix : Fin N) (j : Fin m) (idx : s.ints 396=ix) (stride : s.ints 434=m) (member : s.ints 422=j)
    (base : 8≤s.ints 430) (zero : s.ints 427=3) (zv : s.reals 3=0)
    (vals : ∀ i : Fin m, s.reals (s.ints 430+ix.val*m+i)=mask U i) :
    ∃ t c, Executes xs tape command s t c ∧ c≤(40+64*m)*N+40*m+112 ∧ t.ints 425≤1 ∧
      (t.ints 425=1 ↔ ∀ i∈U,j≤ i) ∧ t.ints 417=s.ints 430+ix.val*m ∧
      (∀ a, a<416 ∨ a=421 ∨ a=422 ∨ a=423 ∨ a=424 ∨ a=426 ∨ a=427 ∨ 429<a → t.ints a=s.ints a) ∧
      (∀ a, a≠2 → t.reals a=s.reals a) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨a,c,ex,cap,ptr,kg,data_⟩ := locateExec xs tape s
  rw [idx,stride] at ptr cap
  have kn (p : ℕ) (hp : p∉([417,420,428,429]:List ℕ)) : a.ints p=s.ints p := by
    simp at hp; exact kg _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨b,pre,ge,least,regs,mem,io,addr⟩ := firstExec xs tape a U j (by omega) ((kn 422 (by decide)).trans member)
    (fun i=>by rw [ptr,data_.1,vals])
  have rp : b.ints 427=3 := (regs 427 (by decide) (by decide) (by decide)).trans ((kn 427 (by decide)).trans zero)
  have bp : b.ints 417=s.ints 430+ix.val*m := (regs 417 (by decide) (by decide) (by decide)).trans ptr
  have bv : b.reals 3=0 := (mem 3 (by decide)).trans ((congrFun data_.1 3).trans zv)
  let v : ℕ := if b.reals 2≤0 then 1 else 0
  let t := setI b 425 v
  have flag : ∃ f, Executes xs tape firstFlag b t f ∧ f≤24 := by
    by_cases h : b.reals 2≤0
    · have test : (Guard.le 419 427).holds b := by change b.reals _≤b.reals _; rwa [addr,rp,bv]
      exact ⟨16,.yes (p:=8) test (by apply Executes.prim; simp [t,v,h,Machine.step,place,setI]),by decide⟩
    · have test : ¬(Guard.le 419 427).holds b := by change ¬b.reals _≤b.reals _; rwa [addr,rp,bv]
      exact ⟨24,.no (p:=8) test (by apply Executes.prim; simp [t,v,h,Machine.step,place,setI]),by decide⟩
  obtain ⟨f,flag_,lim⟩ := flag
  have lim_ := Nat.mul_le_mul_left (40+64*m) ix.isLt.le
  have jl := j.isLt
  refine ⟨t,c+(40*j.val+40+f),ex.seq (pre.seq flag_),by omega,?_,?_,bp,?_,
    fun p hp=>(mem p hp).trans (congrFun data_.1 p),
    ⟨io.samples.trans data_.2.2.1,io.coins.trans data_.2.2.2.1,io.inputPos.trans data_.2.1,io.output.trans data_.2.2.2.2⟩⟩
  · change v≤1; unfold v; split <;> decide
  · change v=1 ↔ _; rw [←least]; by_cases eq : b.reals 2=0
    · simp [v,eq]
    · simp [v,eq,show ¬b.reals 2≤0 from fun h=>eq (le_antisymm h ge)]
  · intro p hp; change write b.ints 425 v p=_; rw [write,if_neg (by omega),regs _ (by omega) (by omega) (by omega)]
    apply kn; simp; omega

end SeparatedGMM.MachineAnnulusLocate
