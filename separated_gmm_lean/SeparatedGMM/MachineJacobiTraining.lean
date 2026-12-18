import SeparatedGMM.MachineJacobiSetup
import SeparatedGMM.MachineJacobiRun

/-! End-to-end in-place solver used in each nonempty recursive training stage.
Only the observed Gram buffer, two buffer addresses, the width and the public
sweep parameter are inputs. The program initializes its complete basis itself. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiTraining
open Machine MachineCompiler MachineEMArith MachineEMLoops JacobiLoop
open MachineJacobiPlane (Stored address index)
open MachineJacobiPivot (width)
open MachineJacobiStride (word)
variable {m : ℕ}

def code := Stmt.seq MachineJacobiSetup.code (.seq MachineJacobiIdentity.code MachineJacobiRun.code)

def cap (n a u L : ℕ) := MachineJacobiSetup.cap n L + (96*(n*n)+48) + MachineJacobiRun.cap n a u (n*(n-1)*L)

structure Frame (s t : State) (a u n : ℕ) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, (j<180 ∨ 246<j) → (j<690 ∨ 693<j) → j≠698 → j≠702 → j<703 → t.ints j=s.ints j
  cells : ∀ j, 22<j → (j<a ∨ a+2*(n*n)≤j) → (j<u ∨ u+2*(n*n)≤j) → t.reals j=s.reals j

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A : Mat m) (a u L : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*(width m*width m)≤u ∨ u+2*(width m*width m)≤a)
    (stA : Stored s a A) (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=width m)
    (levels : s.ints 697=L) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap (width m) a u L ∧ Frame s t a u (width m) ∧
      Stored t a (run A ((m+2)*(m+1)*L)).1 ∧ Stored t u (run A ((m+2)*(m+1)*L)).2 := by
  let n := width m
  obtain ⟨v,c₁,e₁,k₁,vf,vq,vc,vi,vd⟩ := MachineJacobiSetup.execute xs tape s dim levels
  have vU : v.ints 699=u := (vi _ (by omega) (by omega) (by omega) (by omega)).trans un
  have vN : v.ints 700=n := (vi _ (by omega) (by omega) (by omega) (by omega)).trans dim
  obtain ⟨w,c₂,e₂,k₂,iw,wU⟩ := MachineJacobiIdentity.execute xs tape v u vN vU vq
  have wr (k : ℕ) (h : k<740) : w.ints k=v.ints k := iw.stable k (by omega)
  have wa : Stored w a A := by
    intro i j
    have ii : index i<n := (finSumFinEquiv i).isLt
    have jj : index j<n := (finSumFinEquiv j).isLt
    have e : index i*n+index j<n*n := by
      calc _ < (index i+1)*n := by rw [Nat.add_mul,one_mul];omega
           _ ≤ _ := Nat.mul_le_mul_right _ ii
    have ad : address a i j=a+2*(index i*n+index j) := rfl
    have low (k : ℕ) (hk : k=address a i j ∨ k=address a i j+1) : k<u ∨ u+2*(n*n)≤k := by
      change a+2*(n*n)≤u ∨ u+2*(n*n)≤a at sep
      omega
    have k (k : ℕ) (hk : k=address a i j ∨ k=address a i j+1) : w.reals k=s.reals k :=
      (iw.cells k (low k hk)).trans (congrFun vd.1 k)
    rw [←stA i j];simp [word,k _ (.inl rfl),k _ (.inr rfl)]
  have wf : Fixed w := fun j hj => (wr _ (by unfold ptr;omega)).trans (vf j hj)
  obtain ⟨t,c₃,e₃,k₃,tf,ta,tu⟩ := MachineJacobiRun.execute xs tape w A a u (n*(n-1)*L) al ul sep wa wU wf
    ((wr _ (by decide)).trans vc) ((wr _ (by decide)).trans vU)
    ((wr _ (by decide)).trans ((vi _ (by omega) (by omega) (by omega) (by omega)).trans an))
    ((wr _ (by decide)).trans vN) ((wr _ (by decide)).trans vq)
  have idx : n*(n-1)*L=(m+2)*(m+1)*L := by dsimp [n,width];rw [show 2+m=m+2 by omega,show m+2-1=m+1 by omega]
  have vIO : MachineBasinNearest.IO s v := ⟨vd.2.2.1,vd.2.2.2.1,vd.2.2.2.2,vd.2.1⟩
  refine ⟨t,_,e₁.seq (e₂.seq e₃),?_,⟨vIO.trans (iw.toIO.trans tf.toIO),?_,?_⟩,idx ▸ ta,idx ▸ tu⟩
  · change c₁+(c₂+c₃)≤cap n a u L;unfold cap;dsimp only [n] at *;omega
  · intro j ha hb hn hm hc;exact (tf.ints _ hc (by omega) (by unfold MachineJacobiStride.active;omega)).trans
      ((wr _ (by omega)).trans (vi _ (by omega) (by omega) (by omega) (by omega)))
  · intro k hk ka ku;exact (tf.cells k hk ka ku).trans ((iw.cells k ku).trans (congrFun vd.1 k))

/-- The output retains the actual ordered columns (including phases) and exact
real diagonal entries required by RecursiveTraining.solve and TensorProgram. -/
theorem outputAgreement {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A : Mat m) (ha : Hermitian A) (a u L : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*(width m*width m)≤u ∨ u+2*(width m*width m)≤a)
    (stA : Stored s a A) (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=width m)
    (levels : s.ints 697=L) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap (width m) a u L ∧ Frame s t a u (width m) ∧
      (∀ i, t.reals (address a i i)=(JacobiLoop.output A ha L).2 i) ∧
      (∀ i j, word t (address u j i)=(JacobiLoop.output A ha L).1 i j) := by
  obtain ⟨t,c,ex,b,fr,ta,tu⟩ := execute xs tape s A a u L al ul sep stA un an dim levels
  refine ⟨t,c,ex,b,fr,fun i => congrArg Complex.re (ta i i),?_⟩
  intro i j
  rw [JacobiLoop.output,basisColumns]; exact tu j i

theorem costPolynomial : ∃ C e : ℕ, ∀ n a u L, cap n a u L≤C*(n+a+u+L+1)^e := by
  obtain ⟨B,e,runBound⟩ := MachineJacobiRun.costPolynomial
  refine ⟨B*2^e+800,3*e+3,?_⟩
  intro n a u L
  let T := n+a+u+L+1
  let q := n*(n-1)*L
  have hn : n≤T := by dsimp [T];omega
  have hl : L≤T := by dsimp [T];omega
  have one : 1≤T := by dsimp [T];omega
  have t₁ : T≤T^2 := le_self_pow one (by decide)
  have t₂ : T^2≤T^3 := Nat.pow_le_pow_right one (by decide)
  have tc : 1≤T^3 := Nat.one_le_pow _ _ one
  have hquad : n*n≤T*T := Nat.mul_le_mul hn hn
  have hcu : n*n*L≤T*T*T := Nat.mul_le_mul hquad hl
  have hq : q≤T^3 := by
    have e := Nat.mul_le_mul_right L (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    dsimp [q];nlinarith only [e,hcu]
  have input : n+a+u+q+1≤2*T^3 := by
    have h : n+a+u+1≤T := by dsimp [T];omega
    omega
  have r := (runBound n a u q).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left input e))
  rw [Nat.mul_pow,←pow_mul] at r
  have te : 1≤T^(3*e) := Nat.one_le_pow _ _ one
  have re : MachineJacobiRun.cap n a u q≤(B*2^e)*(T^(3*e)*T^3) := by
    calc _ ≤ (B*2^e)*T^(3*e) := by simpa [Nat.mul_assoc] using r
         _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left (T^(3*e)) tc)
  have cost : MachineJacobiSetup.cap n L+(96*(n*n)+48)≤800*T^3 := by
    unfold MachineJacobiSetup.cap
    nlinarith only [hcu,hquad,hn,t₁,t₂,tc]
  change MachineJacobiSetup.cap n L+(96*(n*n)+48)+MachineJacobiRun.cap n a u q≤(B*2^e+800)*T^(3*e+3)
  rw [pow_add,Nat.add_mul]
  rw [Nat.add_comm (MachineJacobiSetup.cap n L + (96 * (n * n) + 48))]
  exact Nat.add_le_add re (cost.trans (Nat.mul_le_mul_left 800 (by simpa using Nat.mul_le_mul_right (T^3) te)))

end SeparatedGMM.MachineJacobiTraining
