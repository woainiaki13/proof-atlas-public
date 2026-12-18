import SeparatedGMM.MachineGramCursor

/-! Iterate over one entire observed training batch. Every absent or present
row is charged against the same public operation bound. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingBatch
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineTensorNetwork MachineTensorRow
  MachineBilinearPlane MachineGramObservation MachineGramCursor TensorProgram TrainingArray

def body := Stmt.seq tag (.seq MachineGramObservation.code advance)
def code := countdown 38 body
def per (K r j h : ℕ) := 104+MachineGramObservation.cost K r j h+64*(2*r)

def payload {r} (s : State) (W V : ℕ) (row : TrainingViews.View r) : Prop :=
  match row with
  | none => True
  | some (w,z) => Vector s W (fun i=>w i) ∧ Vector s V (fun i=>z i)

structure Rows {r N} (s : State) (T W V : ℕ) (t : Fin N → TrainingViews.View r) : Prop where
  tags : ∀ i : Fin N,s.reals (T+i)=flag (t i)
  views : ∀ i : Fin N,payload s (W+i*(2*r)) (V+i*(2*r)) (t i)

abbrev layoutReg (j : ℕ) := (j<20 ∨ (23<j ∧ j<50 ∧ j≠28)) ∧ j≠9 ∧ j≠26 ∧ j≠27 ∧ j≠35 ∧ j≠37 ∧ j≠38 ∧ j≠39 ∧ j≠42

theorem matAt {r K} {s t : State} {C : ℕ} {D : List (Coeff r K K)}
    (f : ∀ j,C≤j → j<C+2*(D.length*K*r*K) → t.reals j=s.reals j)
    (mat : Matrices s C D) : Matrices t C D := by
  intro u b i j
  let bb : Fin (D.length*K) := ⟨u*K+b,MachineTapeLayout.indexBound u b⟩
  let ii : Fin (D.length*K*r) := ⟨(bb:ℕ)*r+i,MachineTapeLayout.indexBound bb i⟩
  have lim := MachineTapeLayout.indexBound ii j
  change coeffOffset K r u b i j<D.length*K*r*K at lim
  unfold cell atCell
  rw [f _ (by omega) (by omega),f _ (by omega) (by omega)]; exact mat u b i j

theorem vectorAt {m} {s t : State} {B : ℕ} {z : Fin m → ℂ}
    (f : ∀ j,B≤j → j<B+2*m → t.reals j=s.reals j) (v : Vector s B z) : Vector t B z := by
  intro i; unfold cell atCell; rw [f _ (by omega) (by omega),f _ (by omega) (by omega)]; exact v i

theorem payloadAt {m} {s t : State} {B C : ℕ} {row : TrainingViews.View m}
    (f : ∀ j,B≤j → j<B+2*m → t.reals j=s.reals j) (g : ∀ j,C≤j → j<C+2*m → t.reals j=s.reals j)
    (read : payload s B C row) : payload t B C row := by
  cases row with
  | none=>trivial
  | some pair=>exact ⟨vectorAt f read.1,vectorAt g read.2⟩

theorem execute {d obs N K r h} (xs : List Bool) (tape : Tape d obs) (s : State) (D : List (Coeff r K K))
    (T W V C P O X Y A H G1 G2 G I : ℕ) (cap invN : ℝ) (rows : Fin N → TrainingViews.View r)
    (Z : Fin (r*h) → Fin (r*h) → ℂ) (hk : 0<K) (hh : h≤K)
    (buf : Buffers r h K D.length W V C P O X Y A H G1 G2 G I)
    (pre : PrefixBank s K r D.length h C P O G) (wg : s.ints 26=W) (vg : s.ints 27=V)
    (gb : MachineGramUpdate.Input s (r*h) X Y A H G1 G2 G I) (tc : s.ints 35=T) (nc : s.ints 38=N)
    (st : s.ints 34=2*r) (cg : G<C) (wg' : G<W) (vg' : G<V) (tg : G<T)
    (tagTop : T+N≤P) (xTop : W+N*(2*r)+2*r≤P) (yTop : V+N*(2*r)+2*r≤P)
    (raw : Rows s T W V rows) (mat : Matrices s C D) (acc : plane s A Z)
    (hv : s.reals H=cap) (iv : s.reals I=invN) (hn : 0≤cap) :
    ∃ t c, Executes xs tape code s t c ∧ c≤per K r D.length h*N+8 ∧
      plane t A (fun i j=>Z i j+∑ a,term D hh cap invN (rows a) i j) ∧
      (∀ j,layoutReg j → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j<P → j≠G1 → j≠G2 → j≠G → t.reals j=s.reals j) ∧
      (∀ j,A+2*((r*h)*(r*h))≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction N generalizing s T W V Z with
  | zero=>
    exact ⟨s,8,.untilDone (s:=s) (g:=.zero 38) nc,by simp,by simpa using acc,fun _ _=>rfl,fun _ _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ N ih=>
    let a := setI s 38 N
    have ai (j : ℕ) (ne : j≠38) : a.ints j=s.ints j := by simp [a,setI,write,ne]
    have dec_ : Executes xs tape (.prim (.dec 38) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,nc]
    obtain ⟨b,ct,tag_,ctb,b37,bi,br,bs,bc,bo⟩ := tagExec xs tape a T (rows 0)
      ((ai _ (by decide)).trans tc) (by have := buf.lh; have := buf.hg; have := buf.g12; have := buf.g2; omega) (by simpa using raw.tags 0)
    have bk (j : ℕ) (hj : j<50) (n37 : j≠37) (n38 : j≠38) := (bi j hj n37).trans (ai j n38)
    have eb : MachineAtScale.enc b W V (rows 0) := by
      have store_ : payload s W V (rows 0) := by simpa using raw.views 0
      have pb := payloadAt (t:=b) (fun j lo _ =>br j (by have := buf.lw; omega)) (fun j lo _=>br j (by have := buf.lv; omega)) store_
      cases eq : rows 0 with
      | none=>simpa [eq,MachineAtScale.enc] using b37
      | some x=>rw [eq] at pb b37; exact ⟨b37,pb⟩
    have pp : PrefixBank b K r D.length h C P O G := by cases pre; constructor <;> rw [bk _ (by decide) (by decide) (by decide)] <;> assumption
    have gb' : MachineGramUpdate.Input b (r*h) X Y A H G1 G2 G I := by cases gb; constructor <;> rw [bk _ (by decide) (by decide) (by decide)] <;> assumption
    have accum : plane b A Z := by intro i j; unfold cell atCell; rw [br _ (by have := buf.lh; have := buf.hg; have := buf.g12; have := buf.g2; have := buf.before; have := buf.seed; have := buf.x; have := buf.y; have := buf.out; omega),br _ (by have := buf.lh; have := buf.hg; have := buf.g12; have := buf.g2; have := buf.before; have := buf.seed; have := buf.x; have := buf.y; have := buf.out; omega)]; exact acc i j
    obtain ⟨c,cc,read,ccb,rowVal,ci,cr,ch,cs,cco,co⟩ := MachineGramObservation.execute xs tape b D W V C P O X Y A H G1 G2 G I cap invN (rows 0) Z hk hh buf pp
      ((bk _ (by decide) (by decide) (by decide)).trans wg) ((bk _ (by decide) (by decide) (by decide)).trans vg) gb' eb
      (matAt (fun j hj _=>br j (by have := buf.lc; omega)) mat) accum ((br _ buf.lh).trans hv) ((br _ buf.li).trans iv) hn
    have ck (j : ℕ) (hj : j<20 ∨ (23<j ∧ j<50 ∧ j≠28)) (h9 : j≠9) (h42 : j≠42) (n37 : j≠37) (n38 : j≠38) :=
      (ci j hj h9 h42).trans (bk j (by omega) n37 n38)
    obtain ⟨u,advance_,u26,u27,u35,ui,ud⟩ := advanceExec xs tape c (2*r) ((ck _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st)
    have uk (j : ℕ) (pred : layoutReg j) : u.ints j=s.ints j := by
      rcases pred with ⟨hj,h9,n26,n27,n35,n37,n38,n39,h42⟩
      exact (ui j n26 n27 n35 n39).trans (ck j hj h9 h42 n37 n38)
    have um : u.ints 38=N := by rw [ui _ (by decide) (by decide) (by decide) (by decide),ci _ (by decide) (by decide) (by decide),bi _ (by decide) (by decide)]; simp [a,setI,write]
    obtain ⟨lc,lw,lv,lh,li,hg,ig,g12,g2,before,bC,bW,bV,bP,bX,bY,bA⟩ := buf
    have low (j : ℕ) (lj : 30≤j) (hP : j<P) (n1 : j≠G1) (n2 : j≠G2) (ng : j≠G) : u.reals j=s.reals j :=
      (congrFun ud.1 j).trans ((cr j lj hP n1 n2 ng).trans (br j lj))
    have mid (j : ℕ) (gt : G<j) (hP : j<P) : u.reals j=s.reals j := low j (by omega) hP (by omega) (by omega) (by omega)
    have high (j : ℕ) (gt : A+2*((r*h)*(r*h))≤j) : u.reals j=s.reals j :=
      (congrFun ud.1 j).trans ((ch j gt).trans (br j (by omega)))
    have npre : PrefixBank u K r D.length h C P O G := by cases pre; constructor <;> rw [uk _ (by decide)] <;> assumption
    have ngb : MachineGramUpdate.Input u (r*h) X Y A H G1 G2 G I := by cases gb; constructor <;> rw [uk _ (by decide)] <;> assumption
    have umatrix : plane u A (fun i j=>Z i j+term D hh cap invN (rows 0) i j) := by
      intro i j; unfold cell atCell; simp only [ud.1]; exact rowVal i j
    have xB := xTop; have yB := yTop
    rw [Nat.succ_mul N (2*r)] at xB yB
    have views : Rows u (T+1) (W+2*r) (V+2*r) (fun i : Fin N=>rows i.succ) := by
      constructor
      · intro i; rw [mid _ (by omega) (by omega)]; simpa +arith using raw.tags i.succ
      · intro i
        have bx := Nat.mul_le_mul_right (2*r) (Nat.le_of_lt i.isLt)
        apply payloadAt (s:=s) (fun j lo up=>mid _ (by omega) (by omega)) (fun j lo up=>mid _ (by omega) (by omega))
        simpa +arith [Nat.add_mul] using raw.views i.succ
    obtain ⟨t,cost',tail,bt,out,ti,tr,th,ts,tcoin,tout⟩ := ih u (T+1) (W+2*r) (V+2*r) (fun i=>rows i.succ)
      _ ⟨lc,by omega,by omega,lh,li,hg,ig,g12,g2,before,bC,by omega,by omega,bP,bX,bY,bA⟩ npre
      (by rw [u26,ck _ (by decide) (by decide) (by decide) (by decide) (by decide),wg])
      (by rw [u27,ck _ (by decide) (by decide) (by decide) (by decide) (by decide),vg]) ngb
      (by rw [u35,ck _ (by decide) (by decide) (by decide) (by decide) (by decide),tc]) um
      ((uk _ (by decide)).trans st) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) views
      (matAt (fun j lo up=>mid _ (by omega) (by omega)) mat) umatrix
      ((low _ lh (by omega) (by omega) (by omega) (by omega)).trans hv) ((low _ li (by omega) (by omega) (by omega) (by omega)).trans iv)
    have nz : ¬(Guard.zero 38).holds s := by change s.ints 38≠0; omega
    refine ⟨t,_,Executes.untilIter nz (dec_.seq (tag_.seq (read.seq advance_))) tail,?_,?_,fun j pred=>(ti j pred).trans (uk j pred),
      fun j lo hP n1 n2 ng=>(tr j lo hP n1 n2 ng).trans (low j lo hP n1 n2 ng),fun j hj=>(th j hj).trans (high j hj),
      ts.trans (ud.2.2.1.trans (cs.trans bs)),tcoin.trans (ud.2.2.2.1.trans (cco.trans bc)),tout.trans (ud.2.2.2.2.trans (co.trans bo))⟩
    · rw [Nat.mul_succ]; unfold per at *; omega
    · intro i j; rw [out]; dsimp only; rw [Fin.sum_univ_succ]; simp [add_assoc]

end SeparatedGMM.MachineTrainingBatch
