import SeparatedGMM.MachineJacobiIdentity
import SeparatedGMM.MachineNatural

/-! Public Jacobi loop counts and scalar pointer installation. -/
namespace SeparatedGMM.MachineJacobiSetup
open Machine MachineInput MachineCompiler MachineOutput MachineNatural MachineEMArith MachineEMLoops
open MachineBasinNearest (Atom block runBlock blockExec)

def fixedCode : ℕ → Stmt
  | 0 => .skip
  | i+1 => .seq (fixedCode i) (.prim (.iconst (ptr i) i) rfl)

theorem fixedExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (n : ℕ) :
    ∃ t, Executes xs tape (fixedCode n) s t (8*n) ∧
      (∀ j<n, t.ints (ptr j)=j) ∧ (∀ k, (∀ j<n,k≠ptr j) → t.ints k=s.ints k) ∧ SameData s t := by
  induction n with
  | zero => exact ⟨s,.skip _,fun _ h => by omega,fun _ _ => rfl,.refl _⟩
  | succ i ih =>
    obtain ⟨v,ex,fx,keep,dat⟩ := ih
    let t := setI v (ptr i) i
    have last : Executes xs tape (.prim (.iconst (ptr i) i) rfl) v t 8 := .prim rfl
    refine ⟨t,?_,?_,?_,dat⟩
    · exact ex.seq last
    · intro j hj;by_cases eq : j=i
      · simp [eq,t,setI,write]
      · have ne : ptr j≠ptr i := by unfold ptr;omega
        simpa [t,setI,write,ne] using fx j (by omega)
    · intro k hk;simpa [t,setI,write,hk i (by omega)] using keep k (fun j hj => hk j (by omega))

def prelude : List Atom := [.mov 692 700,.dec 692]
def code := Stmt.seq (fixedCode 23) (.seq (block prelude) (.seq (mul 702 700 700 690 691)
  (.seq (mul 693 692 700 690 691) (mul 698 693 697 690 691))))

def cap (n L : ℕ) := 272+2*((40+32*n)*n)+(40+32*L)*(n*n)

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) {n L : ℕ}
    (dim : s.ints 700=n) (levels : s.ints 697=L) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap n L ∧ Fixed t ∧ t.ints 702=n*n ∧
      t.ints 698=n*(n-1)*L ∧
      (∀ k, (k<180 ∨ 224<k) → (k<690 ∨ 693<k) → k≠698 → k≠702 → t.ints k=s.ints k) ∧ SameData s t := by
  obtain ⟨w,ew,fw,wi,wd⟩ := fixedExec xs tape s 23
  let v := runBlock prelude w
  have vi (k : ℕ) (hk : k≠692) : v.ints k=w.ints k := by simp [v,prelude,runBlock,Atom.act,setI,write,hk]
  have k (j : ℕ) (lo : 224<j) (ne : j≠692) : v.ints j=s.ints j :=
    (vi j ne).trans (wi j (fun i hi => by unfold ptr;omega))
  have dw : w.ints 700=n := (wi _ (by intro b hb;unfold ptr;omega)).trans dim
  have n' : v.ints 692=n-1 := by simp [v,prelude,runBlock,Atom.act,setI,write,dw]
  have n0 : v.ints 700=n := (vi _ (by decide)).trans dw
  obtain ⟨a,ea,a0,ai,ad⟩ := mulExec xs tape 702 700 700 690 691 v (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [n0] at ea a0
  have ar (j : ℕ) (hj : j=692 ∨ j=700 ∨ j=697) := ai j (by omega) (by omega) (by omega)
  obtain ⟨b,eb,b0,bi,bd⟩ := mulExec xs tape 693 692 700 690 691 a (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [ar 692 (by omega),n',ar 700 (by omega),n0] at eb b0
  have bl : b.ints 697=L := (bi _ (by decide) (by decide) (by decide)).trans ((ar _ (by omega)).trans
    ((k 697 (by omega) (by omega)).trans levels))
  obtain ⟨t,et,t0,ti,td⟩ := mulExec xs tape 698 693 697 690 691 b (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [b0,bl] at et t0
  have stable (j : ℕ) (hj : j<690 ∨ 693<j) (h₁ : j≠698) (h₂ : j≠702) : t.ints j=w.ints j :=
    (ti j (by omega) (by omega) (by omega)).trans ((bi j (by omega) (by omega) (by omega)).trans
      ((ai j (by omega) (by omega) (by omega)).trans (vi j (by omega))))
  have pn := Nat.mul_le_mul_right n (Nat.sub_le n 1)
  have p₁ := Nat.mul_le_mul_left (40+32*L) pn
  have p₂ := Nat.mul_le_mul_left (40+32*n) (Nat.sub_le n 1)
  refine ⟨t,_,ew.seq ((blockExec xs tape prelude w).seq (ea.seq (eb.seq et))),?_,?_,?_,?_,?_,wd.trans (ad.trans (bd.trans td))⟩
  · change 8*23+(16+(((40+32*n)*n+24)+(((40+32*n)*(n-1)+24)+((40+32*L)*((n-1)*n)+24))))≤_
    unfold cap;omega
  · intro j hj;have up : ptr j≤224 := by unfold ptr;omega
    exact (stable _ (by omega) (by omega) (by omega)).trans (fw j (by omega))
  · exact (ti _ (by decide) (by decide) (by decide)).trans ((bi _ (by decide) (by decide) (by decide)).trans a0)
  · simpa [Nat.mul_comm n] using t0
  · intro j h1 h2 h3 h4;exact (stable j h2 h3 h4).trans (wi _ (by intro i hi;unfold ptr;omega))

end SeparatedGMM.MachineJacobiSetup
