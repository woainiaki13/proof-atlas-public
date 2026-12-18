import SeparatedGMM.MachineGroupGraphBank
import SeparatedGMM.MachineAffineGram
import SeparatedGMM.MachineAffineTranspose
import SeparatedGMM.MachineGridScales
import SeparatedGMM.MachineTrainingBatch

/-! Traverse all dyadic scales on one physical training tape. Coefficient
blocks are committed consecutively and remain available to later pair tests. -/
namespace SeparatedGMM.MachineGridBankLoop
open Machine MachineCompiler MachineOutput MachineInput MachineSigns MachineGaussianBatch MachineGroupGraph MachineTensorNetwork
open MachineAffineTranspose (Streams)
open TensorPacked RecursiveTraining

def init : List Assignment := [.const 2004 0,.copy 2005 2000,.copy 2006 2001,.copy 2007 2002]
def bump : List Assignment := [.inc 2004,.inc 2006]
def cell (train : Stmt) := Stmt.seq train (.seq (MachineNatural.add 2005 2003 2008) (assignments bump))
def code (train : Stmt) := Stmt.seq (assignments init) (countdown 2007 (cell train))
def cost (G V C : ℕ) := (C+32*V+56)*G+40

abbrev outside (z : ℕ) := z<2004 ∨ 2008<z
abbrev fixed (z : ℕ) := z<7 ∨ z=379 ∨ (1024≤z ∧ z<1250) ∨ (2000≤z ∧ outside z)

structure Setup {p X} (M : Model p X) (coeff inverse : ℕ) (s : State) : Prop where
  coeffs : s.ints 2000=coeff
  inverses : s.ints 2001=inverse
  count : s.ints 2002=M.J+1
  stride : s.ints 2003=M.stride

def Stable (E : State→Prop) := ∀ {a b : State}, b.reals=a.reals → (∀ j,outside j → b.ints j=a.ints j) → E a → E b

noncomputable def slab {p X} (M : Model p X) (i : Fin (M.J+1)) :=
  trained M.schedule (GridTraining.readTape (M.read i) M.batch)

def Single {d obs p X xs} (tape : Tape d obs) (M : Model p X) (E : State→Prop) (train : Stmt) (cost coeff inverse : ℕ) :=
  ∀ i : Fin (M.J+1),∀ s : State, E s → Setup M coeff inverse s →
    s.ints 2004=i → s.ints 2005=coeff+i.val*M.stride → s.ints 2006=inverse+i.val →
    ∃ t c,Executes xs tape train s t c ∧ c≤cost ∧ E t ∧
      Matrices t (coeff+i.val*M.stride) (slab M i) ∧
      (∀ j,30≤j → (j < inverse+(M.J+1) ∨ coeff≤j ∧ j<coeff+i.val*M.stride) → t.reals j=s.reals j) ∧
      (∀ j,fixed j ∨ 2004≤j ∧ j≤2007 → t.ints j=s.ints j) ∧ Streams s t

structure Frame (s t : State) (coeff : ℕ) : Prop extends Streams s t where
  regs : ∀ j,fixed j → t.ints j=s.ints j
  prefix_ : ∀ j,30≤j → j<coeff → t.reals j=s.reals j

theorem execute {d obs p X} (xs : List Bool) (tape : Tape d obs) (M : Model p X) (E : State→Prop)
    (env : Stable E) (train : Stmt) (C coeff inverse : ℕ) (lo : 30≤coeff)
    (run : Single (xs:=xs) tape M E train C coeff inverse) (s : State) (setup : Setup M coeff inverse s) (ready : E s) :
    ∃ t c,Executes xs tape (code train) s t c ∧ c≤cost (M.J+1) M.stride C ∧ E t ∧
      (∀ i : Fin (M.J+1),Matrices t (coeff+i.val*M.stride) (slab M i)) ∧ Frame s t (inverse+(M.J+1)) := by
  let G := M.J+1
  let inv (i : ℕ) (u : State) := Frame s u (inverse+(M.J+1)) ∧ E u ∧ u.ints 2004=i ∧ u.ints 2005=coeff+i*M.stride ∧
    u.ints 2006=inverse+i ∧ (∀ z : Fin (M.J+1),z.val < i → Matrices u (coeff+z.val*M.stride) (slab M z))
  let a := assigned s init
  have ai (j : ℕ) (hj : outside j) : a.ints j=s.ints j := by
    have ne (r : ℕ) (l : 2004≤r) (h : r≤2007) : j≠r := by unfold outside at hj; omega
    simp (disch:=omega) [a,init,assigned,Assignment.act,setI,write,ne]
  have fOutside (j : ℕ) (hj : fixed j) : outside j := by unfold fixed outside at *; omega
  have base : inv 0 a := by
    exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,fun j h=>ai j (fOutside j h),fun _ _ _=>rfl⟩,
      env (a:=s) (b:=a) rfl ai ready,rfl,by simpa using setup.coeffs,by simpa using setup.inverses,by simp⟩
  have each (i : ℕ) (hi : i<G) (u : State) (ok : inv i u) (_ : u.ints 2007=G-i) :
      ∃ t c,Executes xs tape (cell train) (setI u 2007 (G-(i+1))) t c ∧ c≤C+32*M.stride+32 ∧
        inv (i+1) t ∧ t.ints 2007=G-(i+1) := by
    let z : Fin (M.J+1) := ⟨i,hi⟩
    let q := setI u 2007 (G-(i+1))
    obtain ⟨fr,eu,idx,cp,ip,old⟩ := ok
    have qi (j : ℕ) (neq : j≠2007) : q.ints j=u.ints j := by simp [q,setI,write,neq]
    have fix (j : ℕ) (hj : fixed j) : q.ints j=s.ints j :=
      (qi j (by have := fOutside j hj; unfold outside at this; omega)).trans (fr.regs j hj)
    have qs : Setup M coeff inverse q := ⟨(fix 2000 (by decide)).trans setup.coeffs,
      (fix 2001 (by decide)).trans setup.inverses,(fix 2002 (by decide)).trans setup.count,(fix 2003 (by decide)).trans setup.stride⟩
    have eq_ : E q := env (a:=u) (b:=q) rfl (fun j hj=>qi j (by unfold outside at hj; omega)) eu
    obtain ⟨v,c,hv,cap,ev,mat,mem,regs,io⟩ := run z q eq_ qs ((qi _ (by decide)).trans idx)
      ((qi _ (by decide)).trans cp) ((qi _ (by decide)).trans ip)
    obtain ⟨w,hw,ptr,wi,wd⟩ := MachineNatural.addExec xs tape 2005 2003 2008 v (by decide)
    let t := assigned w bump
    have stride := (regs 2003 (Or.inl (by decide))).trans qs.stride
    rw [stride] at ptr hw
    have ti (j : ℕ) (hj : outside j) : t.ints j=v.ints j := by
      have ne (r : ℕ) (l : 2004≤r) (h : r≤2008) : j≠r := by unfold outside at hj; omega
      simp (disch:=omega) [t,bump,assigned,Assignment.act,setI,write,ne,wi j (ne 2008 (by decide) (by decide))
        (ne 2005 (by decide) (by decide))]
    have tr : t.reals=v.reals := wd.1
    have all : Streams s t := ⟨wd.2.2.1.trans (io.samples.trans fr.samples),
      wd.2.2.2.1.trans (io.coins.trans fr.coins),wd.2.2.2.2.trans (io.output.trans fr.output),
      wd.2.1.trans (io.inputPos.trans fr.inputPos)⟩
    refine ⟨t,_,hv.seq (hw.seq (assignmentsExec xs tape bump w)),?_,
      ⟨⟨all,fun j hj=>(ti j (fOutside j hj)).trans ((regs j (Or.inl hj)).trans (fix j hj)),
        fun j jl jh=>(congrFun tr j).trans ((mem j jl (Or.inl jh)).trans (fr.prefix_ j jl jh))⟩,
        env tr ti ev,?_,?_,?_,?_⟩,?_⟩
    · change c+(32*M.stride+16+16)≤_; omega
    · simp [t,bump,assigned,Assignment.act,setI,write,wi 2004 (by decide) (by decide),
        regs 2004 (Or.inr (by decide)),qi 2004 (by decide),idx]
    · simp [t,bump,assigned,Assignment.act,setI,write,ptr,regs 2005 (Or.inr (by decide)),
        qi 2005 (by decide),cp,Nat.succ_mul,Nat.add_assoc]
    · simp [t,bump,assigned,Assignment.act,setI,write,wi 2006 (by decide) (by decide),
        regs 2006 (Or.inr (by decide)),qi 2006 (by decide),ip,Nat.add_assoc]
    · intro b hb
      by_cases last : b.val=i
      · have same : b=z := Fin.ext last
        subst b
        intro g b i j; simpa only [MachineTensorRow.cell,MachineTensorRow.atCell,tr] using mat g b i j
      have before := Nat.mul_le_mul_right M.stride (show b.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at before
      apply MachineTrainingBatch.matAt _ (old b (by omega))
      intro j jl jh
      change j<coeff+b.val*M.stride+2*((trained M.schedule (GridTraining.readTape (M.read b) M.batch)).length*M.width*M.r*M.width) at jh
      rw [show (trained M.schedule (GridTraining.readTape (M.read b) M.batch)).length=M.n from lengthData ..] at jh
      change j<coeff+b.val*M.stride+M.stride at jh
      exact (congrFun tr j).trans (mem j (by omega) (Or.inr ⟨by omega,by change j<coeff+i*M.stride; omega⟩))
    · simp [t,bump,assigned,Assignment.act,setI,write,wi 2007 (by decide) (by decide),regs 2007 (Or.inr (by decide)),q]
  have cnt : a.ints 2007=G := setup.count
  obtain ⟨t,c,ht,cap,⟨fr,env',_,_,_,mats⟩,_⟩ := MachineAffineGram.boundedCountdown xs tape (cell train) 2007 G
    (C+32*M.stride+32) inv each 0 (Nat.zero_le _) a base (by simpa using cnt)
  refine ⟨t,_,(assignmentsExec xs tape init s).seq ht,?_,env',fun i=>mats i i.isLt,fr⟩
  change 32+c≤_
  simp only [Nat.sub_zero] at cap
  change 32+c≤(C+32*M.stride+56)*G+40
  rw [show C+32*M.stride+32+24=C+32*M.stride+56 by omega] at cap
  omega

end SeparatedGMM.MachineGridBankLoop
