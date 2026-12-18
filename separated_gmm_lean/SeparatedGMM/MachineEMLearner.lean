import SeparatedGMM.MachineEMFitted
import SeparatedGMM.MachineTapePrefix
import SeparatedGMM.MachineBasinFit
import SeparatedGMM.RecoveryCompilerInterface

/-! Terminal compilation reduces to the exact physical initializer on its public
prefix. This file pays for the unary input, validated refinement and terminal halt. -/
noncomputable section
namespace SeparatedGMM.MachineEMLearner
open Machine MachineCompiler MachineInput MachineEMLayout PhysicalLearner

abbrev inputs (k d S R t : ℕ) : Fin 5→ℕ := ![d,k,S,R,t]

structure Parsed (s : State) (k d S R t : ℕ) : Prop where
  regs : ∀ i : Fin 5,s.ints i.val=inputs k d S R t i
  rest : ∀ j,5≤j → s.ints j=0
  reals : s.reals=(fun _ => 0)
  samples : s.samples=0
  coins : s.coins=0
  output : s.outputRev=[]

theorem parse (k d S R t n : ℕ) (tape : Tape d n) :
    ∃ s,Executes (unaryInput k d S R t) tape (readAll 0 5 5) {} s (32*(d+k+S+R+t)+120) ∧
      Parsed s k d S R t := by
  obtain ⟨z,h,_,bi,re,sm,co,out⟩ := readAllExec tape [d,k,S,R,t] 0 5 (by simp)
    (unaryInput k d S R t) [] [] {} (by simp [unaryInput,encode,unary]) rfl
  refine ⟨z,by simpa +arith using h,?_,?_,re,sm,co,out⟩
  · intro i; fin_cases i <;> simp [bi,store,write,inputs]
  · intro j hj; by_cases eq : j=5
    · subst j; simp [bi,store,write]
    · simp [bi,store,write,eq,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,
        show j≠3 by omega,show j≠4 by omega]

/-- The initializer interface uses exactly its own public tape length. The
observational estimate is the result already specified by the original-space pilot. -/
def Prefix (A : ℕ) (init : Stmt) (K e : ℕ) : Prop :=
  ∀ {k d S R t : ℕ} (hk : 3≤k) (hd : 1≤d) (ks : k≤S) (hr : 1≤R) (ht : 3≤t)
    (tape : Tape d (FullInitialization.budget A k d S R hk ks hr)) (s : State), Parsed s k d S R t →
    ∃ z c, Executes (unaryInput k d S R t) tape init s z c ∧ c≤K*(d+k+S+R+t)^e ∧
      (∀ i : Fin 5,z.ints i.val=inputs k d S R t i) ∧ z.samples=FullInitialization.budget A k d S R hk ks hr ∧
      z.outputRev=[] ∧ z.ints 8=k*(d+2) ∧ 22<z.ints 9 ∧
      MachineBasinFit.Result z (z.ints 9) (MachineStreamOrder.firstRead A k d S R hk hd ks hr
        (MachineTapeLayout.history tape))

def body (init : Stmt) := Stmt.seq (readAll 0 5 5) (.seq init (.seq (clear 10) MachineEMFitted.code))

private theorem remainingCost : ∃ C a : ℕ, ∀ k d S R t : ℕ, 1≤d →
    32*(d+k+S+R+t)+136+MachineEMFitted.cost.eval (inputs k d S R t)≤C*(d+k+S+R+t)^a := by
  let term : MachineSchedule.Expr 5 := .plus (.plus (.times (.nat 32)
    (.plus (.plus (.plus (.plus (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))) (.nat 136)) MachineEMFitted.cost
  obtain ⟨C,a,h⟩ := MachineSchedule.polynomialBound term
  refine ⟨C,a,fun k d S R t hd => h _ (inputs k d S R t) (by omega) ?_⟩
  intro i; fin_cases i <;> dsimp [inputs] <;> omega

attribute [local irreducible] MachineStreamOrder.firstRead FullInitialization.budget
  EMRecovery.fitted EMRecovery.samples EMRecovery.iterations MachineEMFitted.cost

theorem firstHistory {m b d n : ℕ} (h : History d n) (cap : m+b≤n) :
    MachineTapeLayout.history (MachineTapePrefix.take (Machine.Tape.mk h.1 h.2) ((Nat.le_add_right m b).trans cap)) =
      (AffineFit.pastAndFresh d m b (LearnerPadding.prefixHistory cap h)).1 := by
  apply Prod.ext <;> funext i <;> rfl

theorem estimateOnPrefix {A k d S R t n : ℕ} (hk : 3≤k) (hd : 1≤d) (ks : k≤S) (hr : 1≤R) (ht : 1≤t)
    (cap : size A k d S R t hk ks hr≤n) (h : History d n) (hn : 0<EMRecovery.samples d k S R t) :
    let x := inputs k d S R t
    let tape : Tape d n := ⟨h.1,h.2⟩
    let M := FullInitialization.budget A k d S R hk ks hr
    let short := MachineTapePrefix.take tape ((Nat.le_add_right M _).trans cap)
    let q := MachineStreamOrder.firstRead A k d S R hk hd ks hr (MachineTapeLayout.history short)
    MachineEMCompiled.fitted x tape M (by exact Nat.zero_lt_of_lt hk) hn q=
      MachineOrderLearner.read A k d S R t n hk hd ks hr ht cap h := by
  intro x tape M short q
  let parts := EMRecovery.physicalTape d k S R t M (LearnerPadding.prefixHistory cap h)
  have first : MachineTapeLayout.history short=parts.1 := firstHistory h cap
  have param := congrArg (MachineStreamOrder.firstRead A k d S R hk hd ks hr) first
  have grid : MachineEMIteration.grid tape M (EMRecovery.samples d k S R t) (EMRecovery.iterations d t)=parts.2 :=
    MachineEMFitted.physicalGrid x tape M cap
  unfold MachineEMCompiled.fitted MachineOrderLearner.read
  dsimp only []
  exact (congrArg (EMRecovery.fitted d k S R t (by omega) hn q) grid).trans
    (congrArg (fun a => EMRecovery.fitted d k S R t (by omega) hn a parts.2) param)

private theorem run {A K e k d S R t n} {init : Stmt} (prefix_ : Prefix A init K e)
    (hk : 3≤k) (hd : 1≤d) (ks : k≤S) (hr : 1≤R) (ht : 3≤t)
    (cap : size A k d S R t hk ks hr≤n)
    (paid : 32*(d+k+S+R+t)+136+MachineEMFitted.cost.eval (inputs k d S R t)+K*(d+k+S+R+t)^e≤n)
    (h : History d n) :
    (∃ q : Parameters k d,output (program (body init)) k d S R t n h=some q.words) ∧
    ∀ P : Parameters k d,P.Promised S R separation →
      P.Accurate (MachineOrderLearner.read A k d S R t n hk hd ks hr (by omega) cap h) t →
      output (program (body init)) k d S R t n h=some (MachineOrderLearner.read A k d S R t n hk hd ks hr (by omega) cap h).words := by
  let x := inputs k d S R t
  let xs := unaryInput k d S R t
  let tape : Tape d n := ⟨h.1,h.2⟩
  let M := FullInitialization.budget A k d S R hk ks hr
  have small : M≤n := (Nat.le_add_right M _).trans cap
  let short := MachineTapePrefix.take tape small
  obtain ⟨a,parse_,parsed⟩ := parse k d S R t n tape
  obtain ⟨z,c,ini,bi,regs,sm,out,len,lo,store⟩ := prefix_ hk hd ks hr ht short a parsed
  let u := setI z 10 0
  have clear_ : Executes xs tape (clear 10) z u 8 := .prim rfl
  have rg (i : Fin 5) : u.ints i.val=x i := by
    simpa only [u,setI,write,if_neg (show i.val≠10 by omega)] using regs i
  have bound : u.samples+EMSchedule.observations.eval x≤n := by
    change z.samples+_≤_; rw [sm,MachineEMCompiled.observationCount,Nat.mul_comm]; exact cap
  obtain ⟨_,w,g,_,em,bg,_,_,⟨p,pout⟩,good⟩ := MachineEMFitted.exec xs x tape u hk hd ht rg len bound
  have whole := parse_.seq ((MachineTapePrefix.execute xs tape small ini).seq (clear_.seq em))
  have value : output (program (body init)) k d S R t n h=some w.outputRev.reverse :=
    run_compiled whole (by change _≤n; dsimp only [x] at bg; omega)
  have empty : u.outputRev=[] := out
  refine ⟨⟨p,value.trans (by rw [pout,empty,List.append_nil,List.reverse_reverse])⟩,?_⟩
  intro P hp accurate
  have sp : 0<(S:ℝ) := by exact_mod_cast (show 0<S by omega)
  have pos (i : Fin k) : 0<P.weight i := (show (0:ℝ)<P.weight i from (one_div_pos.mpr sp).trans_le (hp.1 i))
  let hn := (EMRecovery.budget_pos (R:=R) hd (by omega : 0<k) (by omega : 0<S) (by omega : 0<t)).2.1
  let q := MachineStreamOrder.firstRead A k d S R hk hd ks hr (MachineTapeLayout.history short)
  have par : Params u (u.ints 9) q := ⟨store.weight,store.center,store.scale⟩
  have ident : MachineEMCompiled.fitted x tape u.samples (by exact Nat.zero_lt_of_lt hk) hn q=
      MachineOrderLearner.read A k d S R t n hk hd ks hr (by omega) cap h := by
    change MachineEMCompiled.fitted x tape z.samples _ hn q=_
    rw [sm]
    exact estimateOnPrefix hk hd ks hr (by omega) cap h hn
  have flag : u.ints 10=0 := by simp [u,setI,write]
  have hit : P.Accurate (MachineEMCompiled.fitted x tape u.samples (by exact Nat.zero_lt_of_lt hk) hn q) t :=
    (congrArg (fun v => P.Accurate v t) ident).mpr accurate
  have words := (good P q hn pos flag lo par hit).2
  have wq : w.outputRev=(MachineEMCompiled.fitted x tape u.samples (by exact Nat.zero_lt_of_lt hk) hn q).words.reverse :=
    words.trans (by rw [empty,List.append_nil])
  exact value.trans (congrArg some (((congrArg List.reverse wq).trans (List.reverse_reverse _)).trans
    (congrArg Parameters.words ident)))

/-- A bounded physical initializer suffices to realize the statistically analyzed learner. -/
theorem realizes {A K e : ℕ} {init : Stmt} (h : Prefix A init K e) :
    ∃ C a : ℕ, RecoveryCompilerInterface.Realizes A (program (body init)) C a := by
  obtain ⟨B,b,rest⟩ := remainingCost
  refine ⟨B+K,max b e,?_⟩
  intro k d S R t n hk hd ks hr ht cap fuel
  let D := d+k+S+R+t
  have one : 1≤D := by dsimp [D]; omega
  have left := (rest k d S R t hd).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right one (le_max_left b e)))
  have right := Nat.mul_le_mul_left K (Nat.pow_le_pow_right one (le_max_right b e))
  have paid := ((Nat.add_le_add left right).trans_eq (Nat.add_mul _ _ _).symm).trans fuel
  refine ⟨fun z => (run h hk hd ks hr ht cap paid z).1,?_⟩
  intro P hp z ok
  exact ⟨_,(run h hk hd ks hr ht cap paid z).2 P hp ok,ok⟩

theorem uniform_of_prefix (prefixes : ∀ A : ℕ,1≤A → ∃ init K e,Prefix A init K e) : UniformRecovery := by
  apply RecoveryCompilerInterface.uniform_of_realizes
  intro A ha
  obtain ⟨init,K,e,h⟩ := prefixes A ha
  obtain ⟨C,a,realizes_⟩ := realizes h
  exact ⟨_,C,a,realizes_⟩

end SeparatedGMM.MachineEMLearner
