import SeparatedGMM.MachineJacobiSweep

/-! Count the public number of Jacobi sweeps on any stored input matrix. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiRun
open Machine MachineCompiler MachineInput MachineOutput MachineEMArith MachineEMLoops JacobiLoop
open MachineJacobiPlane (Stored)
open MachineJacobiPivot (width)
open MachineJacobiStride (active)
variable {m : ℕ}

def code := countdown 698 MachineJacobiSweep.code
def cap (n a u q : ℕ) := (MachineJacobiSweep.cap n a u+24)*q+8

structure Frame (s t : State) (a u n : ℕ) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j,j<703 → j≠698 → ¬active j → t.ints j=s.ints j
  cells : ∀ j,22<j → (j<a ∨ a+2*(n*n)≤j) → (j<u ∨ u+2*(n*n)≤j) → t.reals j=s.reals j

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A : Mat m) (a u q : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*(width m*width m)≤u ∨ u+2*(width m*width m)≤a)
    (stA : Stored s a A) (stU : Stored s u (1 : Mat m)) (fx : Fixed s) (counter : s.ints 698=q)
    (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=width m) (sq : s.ints 702=width m*width m) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap (width m) a u q ∧ Frame s t a u (width m) ∧
      Stored t a (run A q).1 ∧ Stored t u (run A q).2 := by
  let I (r : ℕ) (v : State) := Frame s v a u (width m) ∧ Stored v a (run A r).1 ∧ Stored v u (run A r).2
  have init : I 0 s := ⟨⟨.refl _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,stA,stU⟩
  have one (r : ℕ) (_ : r<q) (v : State) (inv : I r v) (_ : v.ints 698=q-r) :
      ∃ t c, Executes xs tape MachineJacobiSweep.code (setI v 698 (q-(r+1))) t c ∧
        c≤MachineJacobiSweep.cap (width m) a u ∧ I (r+1) t ∧ t.ints 698=q-(r+1) := by
    let w := setI v 698 (q-(r+1))
    obtain ⟨fr,wa,wu⟩ := inv
    have keep (k : ℕ) (hk : k<703) (nk : k≠698) (ac : ¬active k) : w.ints k=s.ints k := by
      simpa [w,setI,write,nk] using fr.ints k hk nk ac
    have f : Fixed w := by
      intro j hj;have le : ptr j≤224 := by unfold ptr;omega
      exact (keep _ (by omega) (by omega) (by unfold active;omega)).trans (fx j hj)
    obtain ⟨t,c,ex,cap_,tf,ta,tu⟩ := MachineJacobiSweep.execute xs tape w (run A r).1 (run A r).2 a u al ul sep
      wa wu f ((keep 699 (by decide) (by decide) (by decide)).trans un)
      ((keep 701 (by decide) (by decide) (by decide)).trans an)
      ((keep 700 (by decide) (by decide) (by decide)).trans dim)
      ((keep 702 (by decide) (by decide) (by decide)).trans sq)
    refine ⟨t,c,ex,cap_,⟨⟨fr.toIO.trans ((show MachineBasinNearest.IO v w from ⟨rfl,rfl,rfl,rfl⟩).trans tf.toIO),
      fun j hj hn ha => (tf.ints j hj ha).trans (keep j hj hn ha),
      fun j hj a b => (tf.cells j hj a b).trans (fr.cells j hj a b)⟩,ta,tu⟩,?_⟩
    rw [tf.ints _ (by decide) (by decide)];rfl
  obtain ⟨t,c,ex,b,fr,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape MachineJacobiSweep.code 698 q
    (MachineJacobiSweep.cap (width m) a u) I one 0 (by omega) s init (by simpa using counter)
  exact ⟨t,c,ex,by simpa [cap] using b,fr⟩

/-- Joint uniform polynomial charge, independent of all matrix entries. -/
theorem costPolynomial : ∃ C e : ℕ, ∀ n a u q, cap n a u q≤C*(n+a+u+q+1)^e := by
  obtain ⟨B,e,h⟩ := MachineJacobiOffsets.costPolynomial
  refine ⟨B+5000,e+3,?_⟩
  intro n a u q
  let T := n+a+u+q+1
  have one : 1≤T := by dsimp [T];omega
  have hn : n≤T := by dsimp [T];omega
  have hq : q≤T := by dsimp [T];omega
  have hbase : n+a+u+1≤T := by dsimp [T];omega
  have powE := Nat.pow_le_pow_left hbase e
  have off : MachineJacobiOffsets.cap n a u≤B*T^e := (h n a u).trans (Nat.mul_le_mul_left B powE)
  have tp : 1≤T^e := Nat.one_le_pow _ _ one
  have quad : n*n≤T*T := Nat.mul_le_mul hn hn
  have m₁ : 1≤T*T := by nlinarith
  have m₂ : T≤T*T := by nlinarith
  have m₃ : T*T≤T*T*T := by nlinarith
  have exp : 1≤T^e*T^3 := by have := Nat.one_le_pow 3 T one; nlinarith
  have p3 : T^3≤T^e*T^3 := by simpa using Nat.mul_le_mul_right (T^3) tp
  have p1 : T^e*T≤T^e*T^3 := Nat.mul_le_mul_left _ (by nlinarith [m₂,m₃])
  have q1 : T^e*q≤T^e*T := Nat.mul_le_mul_left _ hq
  have lin : n*q≤T*T := Nat.mul_le_mul hn hq
  have cube : n*n*q≤T*T*T := Nat.mul_le_mul quad hq
  have oc : MachineJacobiOffsets.cap n a u*q≤B*(T^e*T^3) := by
    calc _ ≤ (B*T^e)*q := Nat.mul_le_mul_right _ off
         _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (q1.trans p1)
  change _ ≤ (B+5000)*T^(e+3)
  rw [pow_add]
  unfold cap MachineJacobiSweep.cap MachineJacobiPrepare.cap
  nlinarith only [oc,cube,lin,hq,exp,p3,m₁,m₂,m₃]

end SeparatedGMM.MachineJacobiRun
