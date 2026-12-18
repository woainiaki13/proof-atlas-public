import SeparatedGMM.MachineTensorLayer

/-! Evaluate a dynamic sequence of compact Jacobi coefficient tensors on the
real register bank. Each level uses the finite loops of MachineTensorLayer. -/
noncomputable section
namespace SeparatedGMM.MachineTensorNetwork
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorRow
  MachineTensorLayer TensorProgram TensorPacked

def init : List Assignment := [.copy 85 62,.copy 58 80]
def body := Stmt.seq (assignments init) (.seq layer (.prim (.icopy 81 85) rfl))
def network := countdown 59 body

def levelCost (K r : ℕ) := (colCost K r+24)*K+32

def coeffOffset (K r u b i j : ℕ) := ((u*K+b)*r+i)*K+j

def Matrices {K r} (s : State) (C : ℕ) (l : List (Coeff r K K)) :=
  ∀ (u : Fin l.length) (b : Fin K) (i : Fin r) (j : Fin K), cell s C (coeffOffset K r u b i j)=l[u] b i j

def Vector {K : ℕ} (s : State) (P : ℕ) (x : Fin K → ℂ) := ∀ i : Fin K, cell s P i=x i

theorem runStep {d n} (xs : List Bool) (tape : Tape d n) (s : State) (K r W P C O : ℕ)
    (lay : Layout s K r W P C O) (wLo : 30≤W) (pLo : 30≤P) (cLo : 30≤C) (oLo : 30≤O)
    (safeW : W+2*r≤O) (safeP : P+2*K≤O) (safeC : C+2*(K*r*K)≤O) :
    ∃ t, Executes xs tape body s t (levelCost K r) ∧ Layout t K r W O (C+2*(K*r*K)) (O+2*K) ∧
      (∀ j, 30≤j → j<O ∨ O+2*K≤j → t.reals j=s.reals j) ∧ t.ints 59=s.ints 59 ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧
      (∀ b : Fin K, cell t O b=entry s K r W P C b) := by
  let a := assigned s init
  have ai (j : ℕ) (h : j≠58) (h' : j≠85) : a.ints j=s.ints j := by simp [a,init,assigned,Assignment.act,setI,write,h,h']
  have ap : Layout a K r W P C O := by cases lay; constructor <;> simpa [ai]
  obtain ⟨u,hu,ul,fr,_,val⟩ := runLayer xs tape K r W P wLo pLo K C O a ap lay.Kreg cLo oLo safeW safeP safeC
  let t := setI u 81 (u.ints 85)
  have ptr : u.ints 85=O := (fr.regs 85 (by decide) (by decide) (by decide) (by decide)).trans lay.dst
  have fin : Executes xs tape (.prim (.icopy 81 85) rfl) u t 8 := .prim rfl
  refine ⟨t,?_,?_,fr.reals,(fr.regs 59 (by decide) (by decide) (by decide) (by decide)).trans (ai _ (by decide) (by decide)),
    fr.samples,fr.coins,fr.output,val⟩
  · convert (assignmentsExec xs tape init s).seq (hu.seq fin) using 1
    unfold levelCost; change _=8*2+(_+8); omega
  · cases ul
    constructor <;> simp_all [t,setI,write]

def endPrevious (P O K : ℕ) : ℕ → ℕ
  | 0 => P
  | n+1 => O+2*(n*K)

theorem runNetwork {d n K r} (xs : List Bool) (tape : Tape d n) (D : List (Coeff r K K)) (W : ℕ)
    (w : Fin r → ℂ) (wLo : 30≤W) (P C O : ℕ) (s : State) (x : Fin K → ℂ)
    (lay : Layout s K r W P C O) (cnt : s.ints 59=D.length) (pLo : 30≤P) (cLo : 30≤C) (oLo : 30≤O)
    (safeW : W+2*r≤O) (safeP : P+2*K≤O) (safeC : C+2*((D.length*K)*r*K)≤O)
    (mat : Matrices s C D) (vec : Vector s W w) (prev : Vector s P x) :
    ∃ t, Executes xs tape network s t ((levelCost K r+24)*D.length+8) ∧
      Layout t K r W (endPrevious P O K D.length) (C+2*((D.length*K)*r*K)) (O+2*(D.length*K)) ∧
      (∀ j, 30≤j → j<O ∨ O+2*(D.length*K)≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧
      Vector t (endPrevious P O K D.length) (D.foldl (fun v a=>contract a w v) x) := by
  induction D generalizing P C O s x with
  | nil => exact ⟨s,.untilDone (g:=.zero 59) (s:=s) cnt,by simpa [endPrevious] using lay,fun _ _ _=>rfl,rfl,rfl,rfl,prev⟩
  | cons A D ih =>
    let a := setI s 59 D.length
    have ai (j : ℕ) (h : j≠59) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have ap : Layout a K r W P C O := by cases lay; constructor <;> simpa [ai]
    have dec_ : Executes xs tape (.prim (.dec 59) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,cnt]
    let C' := C+2*(K*r*K)
    let O' := O+2*K
    have csplit : C'+2*((D.length*K)*r*K)=C+2*(((A::D).length*K)*r*K) := by dsimp [C']; ring
    have cs : C+2*(K*r*K)≤O := by dsimp only [C'] at csplit; omega
    obtain ⟨b,step,bp,br,b59,bs,bc,bo,bval⟩ := runStep xs tape a K r W P C O ap wLo pLo cLo oLo safeW safeP cs
    have saved (g : ℕ) (h : 30≤g) (e : g+1<O) : atCell b g=atCell s g := by
      simp [atCell,br g h (Or.inl (by omega)),br (g+1) (by omega) (Or.inl e),a,setI]
    have mat' : Matrices b C' D := by
      intro l u i j
      have e : C'+2*(coeffOffset K r l u i j)=C+2*(coeffOffset K r l.succ u i j) := by
        simp only [C',coeffOffset,Fin.val_succ]; ring
      unfold cell
      rw [e,saved _ (by omega)]
      · exact mat l.succ u i j
      · let lv : Fin ((A::D).length*K) := ⟨(l.succ:ℕ)*K+u,MachineTapeLayout.indexBound l.succ u⟩
        let vv : Fin (((A::D).length*K)*r) := ⟨(lv:ℕ)*r+i,MachineTapeLayout.indexBound lv i⟩
        have lim := MachineTapeLayout.indexBound vv j
        change coeffOffset K r l.succ u i j < (A::D).length*K*r*K at lim
        omega
    have vec' : Vector b W w := by
      intro i
      rw [cell,saved _ (by omega) (by omega)]
      exact vec i
    have prev' : Vector b O (contract A w x) := by
      intro u; rw [bval]
      unfold entry contract
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have coeff := mat (⟨0,by simp⟩ : Fin ((A::D).length)) u i j
      simp only [coeffOffset,Nat.zero_mul,Nat.zero_add] at coeff
      change cell s C _*(cell s W i*cell s P j)=_
      rw [coeff,vec i,prev j]; rfl
    obtain ⟨t,tail,tl,tr,ts,tc,to_,tv⟩ := ih O C' O' b (contract A w x) bp (by simpa [a,setI,write] using b59)
      oLo (by dsimp [C']; omega) (by dsimp [O']; omega) (by dsimp [O']; omega) le_rfl
      (by dsimp [O']; omega) mat' vec' prev'
    have nz : ¬(Guard.zero 59).holds s := by change s.ints 59≠0; simp [cnt]
    have nextP : endPrevious O O' K D.length=endPrevious P O K (A::D).length := by
      cases D <;> simp [endPrevious,O',Nat.add_mul,Nat.mul_add]
      all_goals ring
    have nextO : O'+2*(D.length*K)=O+2*((A::D).length*K) := by simp [O',Nat.add_mul]; ring
    refine ⟨t,?_,by rwa [nextP,csplit,nextO] at tl,?_,ts.trans bs,tc.trans bc,to_.trans bo,by simpa [nextP] using tv⟩
    · convert Executes.untilIter nz (dec_.seq step) tail using 1
      simp only [List.length_cons]; ring
    · intro j hj out
      have one : j<O ∨ O+2*K≤j := by dsimp only [O'] at nextO; omega
      have later : j<O' ∨ O'+2*(D.length*K)≤j := by dsimp only [O'] at nextO ⊢; omega
      exact (tr j hj later).trans (br j hj one)

end SeparatedGMM.MachineTensorNetwork
