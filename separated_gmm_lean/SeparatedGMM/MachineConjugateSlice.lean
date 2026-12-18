import SeparatedGMM.MachineGaussianBatch
import SeparatedGMM.MachineTensorRow

/-! Pack a strided column of a stored complex matrix by copying real parts
and negating imaginary parts. All source pointer additions are charged. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineConjugateSlice
open Machine MachineInput MachineCompiler MachineSigns MachineOutput MachineGaussianBatch MachineTensorRow

def adv : List Assignment := [.copy 51 50,.inc 51,.inc 52,.inc 52,.inc 53,.inc 53]
def body := Stmt.seq (.prim (.copy 52 50) rfl) (.seq (.prim (.sub 53 57 51) rfl)
  (.seq (MachineNatural.add 50 54 56) (assignments adv)))
def code := countdown 55 body
structure Bank (s : State) (src dest step : ℕ) : Prop where
  sr : s.ints 50=src
  si : s.ints 51=src+1
  dr : s.ints 52=dest
  di : s.ints 53=dest+1
  stride : s.ints 54=step
  zero : s.ints 57=0

structure Frame (s t : State) (S D step m : ℕ) : Prop where
  bank : Bank t (S+m*step) (D+2*m) step
  regs : ∀ j,j≠50 → j≠51 → j≠52 → j≠53 → j≠55 → j≠56 → t.ints j=s.ints j
  reals : ∀ j,j<D ∨ D+2*m≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (S D span : ℕ)
    (bank : Bank s S D span) (cnt : s.ints 55=m) (z : s.reals 0=0) (distinct : 0<D)
    (safe : ∀ i : Fin m,S+i*span+1<D) :
    ∃ t, Executes xs tape code s t ((32*span+104)*m+8) ∧
      (∀ i : Fin m,cell t D i=conj (atCell s (S+i*span))) ∧ Frame s t S D span m := by
  induction m generalizing s S D with
  | zero=>exact ⟨s,.untilDone (g:=.zero 55) (s:=s) cnt,fun i=>Fin.elim0 i,
      ⟨by simpa using bank,fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  | succ m ih=>
    let a := setI s 55 m
    let b := setR a 52 (s.reals S)
    let c := setR b 53 (-(s.reals (S+1)))
    have sa : S+1<D := by simpa using safe 0
    have dec_ : Executes xs tape (.prim (.dec 55) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have cp : Executes xs tape (.prim (.copy 52 50) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,a,setR,setI,write,bank.sr]
    have neg : Executes xs tape (.prim (.sub 53 57 51) rfl) b c 8 := by
      apply Executes.prim
      simp [Machine.step,place,c,b,a,setR,setI,write,bank.zero,bank.si,bank.dr,show S+1≠D by omega,show 0≠D by omega,z]
    obtain ⟨u,add_,up,ui,ud⟩ := MachineNatural.addExec xs tape 50 54 56 c (by decide)
    have cs : c.ints 54=span := by simpa [c,b,a,setR,setI,write] using bank.stride
    have cr : c.ints 50=S := by simpa [c,b,a,setR,setI,write] using bank.sr
    rw [cr,cs] at up; rw [cs] at add_
    let v := assigned u adv
    have vd := assignedData adv u
    have early (j : ℕ) (hj : j≠D) (hj' : j≠D+1) : v.reals j=s.reals j := by
      rw [show v.reals=c.reals from vd.1.trans ud.1]
      simp [c,b,a,setR,setI,write,bank.dr,bank.di,hj,hj']
    have ukeep (j : ℕ) (h50 : j≠50) (h55 : j≠55) (h56 : j≠56) : u.ints j=s.ints j := by
      simp [ui j h56 h50,c,b,a,setR,setI,write,h55]
    have bk : Bank v (S+span) (D+2) span := by
      constructor <;> simp [v,adv,assigned,Assignment.act,setI,write,up,ukeep 52 (by decide) (by decide) (by decide),
        ukeep 53 (by decide) (by decide) (by decide),ukeep 54 (by decide) (by decide) (by decide),ukeep 57 (by decide) (by decide) (by decide),
        bank.dr,bank.di,bank.zero,bank.stride]
    have vc : v.ints 55=m := by simp [v,adv,assigned,Assignment.act,setI,write,ui 55 (by decide) (by decide),c,b,a,setR]
    have next (i : Fin m) : S+span+i*span+1<D+2 := by
      have bd := safe i.succ
      simp only [Fin.val_succ,Nat.add_mul,one_mul] at bd; omega
    obtain ⟨t,tail,out,f⟩ := ih v (S+span) (D+2) bk vc ((early 0 (by omega) (by omega)).trans z) (by omega) next
    have nz : ¬(Guard.zero 55).holds s := by change s.ints 55≠0; omega
    refine ⟨t,?_,?_,⟨?_,?_,fun j h=>(f.reals j (by omega)).trans (early j (by omega) (by omega)),
      f.samples.trans (vd.2.2.1.trans ud.2.2.1),f.coins.trans (vd.2.2.2.1.trans ud.2.2.2.1),f.output.trans (vd.2.2.2.2.trans ud.2.2.2.2)⟩⟩
    · convert Executes.untilIter nz (dec_.seq (cp.seq (neg.seq (add_.seq (assignmentsExec xs tape adv u))))) tail using 1
      change _=8+(8+(8+(8+(32*span+16+8*6))))+8+_; ring
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Fin.val_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,cell,atCell]
        rw [f.reals D (Or.inl (by omega)),f.reals (D+1) (Or.inl (by omega)),show v.reals=c.reals from vd.1.trans ud.1]
        simp [c,b,a,setR,setI,write,bank.dr,bank.di]
        rfl
      · have val := out j
        have old := safe j.succ
        simp only [Fin.val_succ,Nat.add_mul,one_mul] at old
        have pos : S+span+j*span=S+(j.val+1)*span := by ring
        unfold cell at val ⊢
        rw [pos] at val
        change atCell t (D+2*(j.val+1))=_
        rw [show D+2*(j.val+1)=D+2+2*j by omega,val]
        unfold atCell
        rw [early _ (by simp only [Nat.add_mul,one_mul]; omega) (by simp only [Nat.add_mul,one_mul]; omega),
          early _ (by simp only [Nat.add_mul,one_mul]; omega) (by simp only [Nat.add_mul,one_mul]; omega)]
        rfl
    · simpa +arith [Nat.add_mul] using f.bank
    · intro j n50 n51 n52 n53 n55 n56
      rw [f.regs j n50 n51 n52 n53 n55 n56]
      simp [v,adv,assigned,Assignment.act,setI,write,n51,n52,n53,ukeep j n50 n55 n56]

end SeparatedGMM.MachineConjugateSlice
