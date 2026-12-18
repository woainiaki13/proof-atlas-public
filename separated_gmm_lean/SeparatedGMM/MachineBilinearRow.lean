import SeparatedGMM.MachineBilinearCell
import SeparatedGMM.MachineLoop

/-! Traverse one matrix row for either a compact tensor product or a training
Gram accumulation, with the original complex entries read before overwrite. -/
noncomputable section
namespace SeparatedGMM.MachineBilinearRow
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineBilinearCell MachineTensorRow

abbrev moving (i : Fin 11) := 4 ≤ i.val ∧ i.val < 10
def pos (p : Fin 11 → ℕ) (i : Fin 11) (col : ℕ) := p i + (if moving i then 2*col else 0)
def coord (s : State) (p : Fin 11 → ℕ) (col : ℕ) (i : Fin 11) := s.reals (pos p i col)
def adv : List Assignment := [.inc 54,.inc 54,.inc 55,.inc 55,.inc 56,.inc 56,.inc 57,.inc 57,.inc 58,.inc 58,.inc 59,.inc 59]
def body (op : E) := Stmt.seq (MachineBilinearCell.code op) (assignments adv)
def code (op : E) := countdown 61 (body op)
def bounded (p : Fin 11 → ℕ) (m : ℕ) :=
  (∀ i, 30≤p i) ∧ p 9=p 8+1 ∧ (∀ (i : Fin 11),i≠8 → i≠9 → pos p i m≤p 8 ∧ p i<p 8)

structure Frame (s t : State) (B m : ℕ) : Prop where
  regs : ∀ j,j<100 → (j<54 ∨ 59<j) → j≠61 → t.ints j=s.ints j
  reals : ∀ j,30≤j → j<B ∨ B+2*m≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (p : Fin 11 → ℕ)
    (op : E) (fits : fit op) (safe : bounded p m) (bank : ∀ i,s.ints (ptr i)=p i) (cnt : s.ints 61=m) :
    ∃ t, Executes xs tape (code op) s t ((MachineBilinearCell.cost op+120)*m+8) ∧
      (∀ i : Fin m,cell t (p 8) i=val op (coord s p i)) ∧ Frame s t (p 8) m ∧
      (∀ i,t.ints (ptr i)=pos p i m) := by
  classical
  obtain ⟨lower,nxt,bound⟩ := safe
  let inv (i : ℕ) (v : State) := (∀ j : Fin 11,v.ints (ptr j)=pos p j i) ∧ Frame s v (p 8) i ∧
    ∀ k < i,cell v (p 8) k=val op (coord s p k)
  have init : inv 0 s := ⟨fun j=>by simp [pos,bank],⟨fun _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  have one (i : ℕ) (hi : i<m) (a : State) (iv : inv i a) (_cnt : a.ints 61=m-i) :
      ∃ t, Executes xs tape (body op) (setI a 61 (m-(i+1))) t (MachineBilinearCell.cost op+96) ∧
        inv (i+1) t ∧ t.ints 61=m-(i+1) := by
    obtain ⟨ai,fa,av⟩ := iv
    let b := setI a 61 (m-(i+1))
    have bi (j : Fin 11) : b.ints (ptr j)=pos p j i := by
      have sm : ptr j≠61 := by unfold ptr; omega
      simpa [b,setI,write,sm] using ai j
    have pr : b.ints 58=p 8+2*i := by simpa [ptr,pos,moving] using bi 8
    have ps : b.ints 59=p 8+2*i+1 := by have h:=bi 9; simpa +arith [ptr,pos,moving,nxt] using h
    have lb (j : Fin 11) : 30≤pos p j i := (lower j).trans (Nat.le_add_right ..)
    have original (j : Fin 11) : features b j=coord s p i j := by
      change b.reals (b.ints (ptr j))=s.reals (pos p j i)
      rw [bi]
      apply fa.reals _ (lb j)
      by_cases out : j=8 ∨ j=9
      · rcases out with rfl|rfl <;> simp [pos,moving,nxt]
      · have bd := bound j (fun h=>out (Or.inl h)) (fun h=>out (Or.inr h))
        left
        unfold pos at bd ⊢
        by_cases hv : moving j
        · simp only [if_pos hv] at bd ⊢; omega
        · simp only [if_neg hv,Nat.add_zero] at bd ⊢; exact bd.2
    obtain ⟨c,hc,re,im,ci,cr,cs,cc,co⟩ := MachineBilinearCell.execute xs tape b op fits (fun j=>(bi j).symm ▸ lb j)
      (by rw [pr,ps]; omega)
    let t := assigned c adv
    have td := assignedData adv c
    have ta : t.reals=c.reals := td.1
    have tc (j : ℕ) (hj : j<100) : c.ints j=b.ints j := ci j hj
    have fixed (j : ℕ) (hj : j<100) (out : j<54 ∨ 59<j) : t.ints j=b.ints j := by
      simp [t,adv,assigned,Assignment.act,setI,write,show j≠54 by omega,show j≠55 by omega,show j≠56 by omega,
        show j≠57 by omega,show j≠58 by omega,show j≠59 by omega,tc j hj]
    have frame (j : ℕ) (lj : 30≤j) (outside : j<p 8+2*i ∨ p 8+2*i+2≤j) : t.reals j=a.reals j := by
      rw [ta]; exact cr _ lj (by rw [pr]; omega) (by rw [ps]; omega)
    have orig : features b=coord s p i := funext original
    simp only [pr,ps,orig] at re im
    refine ⟨t,hc.seq (assignmentsExec xs tape adv c),⟨?_,⟨?_,?_,td.2.2.1.trans (cs.trans fa.samples),
      td.2.2.2.1.trans (cc.trans fa.coins),td.2.2.2.2.trans (co.trans fa.output)⟩,?_⟩,?_⟩
    · intro j
      have eq (k : Fin 11) : c.ints (ptr k)=pos p k i := (ci _ (by unfold ptr; omega)).trans (bi k)
      have e0 := eq 0
      have e1 := eq 1
      have e2 := eq 2
      have e3 := eq 3
      have e4 := eq 4
      have e5 := eq 5
      have e6 := eq 6
      have e7 := eq 7
      have e8 := eq 8
      have e9 := eq 9
      have e10 := eq 10
      fin_cases j <;> simp [t,adv,assigned,Assignment.act,setI,write,ptr,pos,moving] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢ <;> omega
    · intro j hj out ne
      exact (fixed j hj out).trans ((show b.ints j=a.ints j by simp [b,setI,write,ne]).trans (fa.regs j hj out ne))
    · intro j lj out
      exact (frame j lj (by omega)).trans (fa.reals j lj (by omega))
    · intro k hk
      by_cases ki : k=i
      · subst k; unfold cell atCell; rw [ta,re,im]
      · have h0 := lower 8
        unfold cell atCell
        rw [frame _ (by omega) (Or.inl (by omega)),frame _ (by omega) (Or.inl (by omega))]
        exact av k (by omega)
    · simpa [b,setI,write] using fixed 61 (by decide) (by decide)
  obtain ⟨t,run,⟨ti,ft,out⟩,_⟩ := MachineLoop.invariant xs tape (body op) 61 m (MachineBilinearCell.cost op+96) inv one 0 (Nat.zero_le _) s init (by simpa using cnt)
  refine ⟨t,?_,fun i=>out i i.isLt,ft,ti⟩
  exact run

end SeparatedGMM.MachineBilinearRow
