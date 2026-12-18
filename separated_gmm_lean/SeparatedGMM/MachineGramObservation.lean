import SeparatedGMM.MachineGramUpdate
import SeparatedGMM.MachineLiftFeature
import SeparatedGMM.MachineAtScale

/-! Lift the two observed views using the learned prefix, then update the
empirical matrix. The option discriminant guards absent rows. -/
noncomputable section
namespace SeparatedGMM.MachineGramObservation
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineTensorNetwork MachineTensorRow MachineTensorScore
  MachineBilinearPlane TensorProgram TensorPacked TrainingArray

def route (w z : ℕ) : List Assignment := [.copy 42 w,.copy 9 z]
def lift (w z : ℕ) := Stmt.seq (assignments (route w z)) MachineLiftFeature.code
def code := Stmt.branch (.zero 37) .skip (.seq (lift 26 10) (.seq (lift 27 11) MachineGramUpdate.code))
def cost (K r depth h : ℕ) := 16+2*(16+MachineLiftFeature.cost K r depth h)+MachineGramUpdate.cost (r*h)

structure PrefixBank (s : State) (K r j h C P O G : ℕ) : Prop where
  Kreg : s.ints 40=K
  rreg : s.ints 41=r
  coeff : s.ints 43=C
  prev : s.ints 44=P
  space : s.ints 45=O
  depth : s.ints 46=j
  active : s.ints 49=h
  gain : s.ints 8=G

theorem PrefixBank.carry {s t : State} {K r j h C P O G} (b : PrefixBank s K r j h C P O G)
    (f : ∀ i,i<50 → t.ints i=s.ints i) : PrefixBank t K r j h C P O G := by
  cases b; constructor <;> rw [f _ (by decide)] <;> assumption

theorem liftAt {d n K r h} (xs : List Bool) (tape : Tape d n) (s : State) (D : List (Coeff r K K))
    (wr zr W C P O Z G : ℕ) (w : Fin r → ℂ) (_wl : wr<40) (zl : zr<40) (wp : s.ints wr=W) (zp : s.ints zr=Z)
    (b : PrefixBank s K r D.length h C P O G) (hk : 0<K) (hh : h≤K) (loC : 30≤C) (loW : 30≤W) (loG : 30≤G)
    (safeC : C+2*((D.length*K)*r*K)≤P) (safeW : W+2*r≤P) (safeP : P+2*K≤O)
    (safeZ : O+2*(D.length*K)+2≤Z) (safeG : G<Z) (mat : Matrices s C D) (vec : Vector s W w) :
    ∃ t, Executes xs tape (lift wr zr) s t (16+MachineLiftFeature.cost K r D.length h) ∧
      Vector t Z (flattenFeature w (fun i : Fin h=>evaluate D w (i.castLE hh))) ∧
      (∀ i,i<50 → i≠9 → i≠42 → t.ints i=s.ints i) ∧
      (∀ i,30 ≤ i → (i < P ∨ O+2*(D.length*K) ≤ i) → (i < Z ∨ Z+2*(r*h) ≤ i) → t.reals i=s.reals i) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s (route wr zr)
  have ai (j : ℕ) (h9 : j≠9) (h42 : j≠42) : a.ints j=s.ints j := by simp [a,route,assigned,Assignment.act,setI,write,h9,h42]
  have p42 : a.ints 42=W := by simpa [a,route,assigned,Assignment.act,setI,write] using wp
  have p9 : a.ints 9=Z := by simpa [a,route,assigned,Assignment.act,setI,write,show zr≠42 by omega] using zp
  have pub : Inputs a K r D.length W C P O := by
    refine ⟨?_,?_,p42,?_,?_,?_,?_⟩ <;> rw [ai _ (by decide) (by decide)]
    exacts [b.Kreg,b.rreg,b.coeff,b.prev,b.space,b.depth]
  obtain ⟨t,run,out,ti,tr,ts,tc,to_⟩ := MachineLiftFeature.execute xs tape a D W C P O Z G w pub
    ((ai 49 (by decide) (by decide)).trans b.active) p9 ((ai 8 (by decide) (by decide)).trans b.gain) hk hh
    loC loW loG safeC safeW safeP safeZ safeG mat vec
  exact ⟨t,(assignmentsExec xs tape (route wr zr) s).seq run,out,fun j hj h9 h42=>(ti j hj).trans (ai j h9 h42),tr,ts,tc,to_⟩

structure Buffers (r h K j W V C P O X Y A H G1 G2 G I : ℕ) : Prop where
  lc : 30≤C
  lw : 30≤W
  lv : 30≤V
  lh : 30≤H
  li : 30 ≤ I
  hg : H<G1
  ig : I<G1
  g12 : G1<G2
  g2 : G2<G
  before : G<P
  coeff : C+2*((j*K)*r*K)≤P
  pos : W+2*r≤P
  neg : V+2*r≤P
  seed : P+2*K≤O
  x : O+2*(j*K)+2≤X
  y : X+2*(r*h)+2≤Y
  out : Y+2*(r*h)+2≤A

def lifted {r K h} (D : List (Coeff r K K)) (hh : h≤K) (w : Fin r → ℂ) :=
  flattenFeature w (fun i : Fin h=>evaluate D w (i.castLE hh))

def term {r K h} (D : List (Coeff r K K)) (hh : h≤K) (H invN : ℝ) (row : TrainingViews.View r) (i j : Fin (r*h)) : ℂ :=
  match row with
  | none=>0
  | some (w,z)=>
    let x := lifted D hh w
    let y := lifted D hh z
    gramValue (x i) (y i) (x j) (y j) ((1/2)*gain H x*gain H y*invN)

theorem execute {d n K r h} (xs : List Bool) (tape : Tape d n) (s : State) (D : List (Coeff r K K))
    (W V C P O X Y A H G1 G2 G I : ℕ) (cap invN : ℝ) (row : TrainingViews.View r) (Z : Fin (r*h) → Fin (r*h) → ℂ)
    (hk : 0<K) (hh : h≤K) (buf : Buffers r h K D.length W V C P O X Y A H G1 G2 G I)
    (pre : PrefixBank s K r D.length h C P O G) (wg : s.ints 26=W) (vg : s.ints 27=V)
    (gb : MachineGramUpdate.Input s (r*h) X Y A H G1 G2 G I) (obs : MachineAtScale.enc s W V row)
    (mat : Matrices s C D) (acc : plane s A Z) (hv : s.reals H=cap) (iv : s.reals I=invN) (hn : 0≤cap) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost K r D.length h ∧
      plane t A (fun i j=>Z i j+term D hh cap invN row i j) ∧
      (∀ j,j<20 ∨ (23<j ∧ j<50 ∧ j≠28) → j≠9 → j≠42 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j<P → j≠G1 → j≠G2 → j≠G → t.reals j=s.reals j) ∧
      (∀ j,A+2*((r*h)*(r*h))≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  rcases row with _|⟨w,z⟩
  · have gate : (Guard.zero 37).holds s := obs
    exact ⟨s,_,Executes.yes gate (.skip _),by unfold cost; omega,by simpa [term] using acc,fun _ _ _ _=>rfl,fun _ _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  · obtain ⟨one,vw,vz⟩ := obs
    have gate : ¬(Guard.zero 37).holds s := by change s.ints 37≠0; omega
    obtain ⟨lc,lw,lv,lh,li,hg,ig,g12,g2,before,coeff,spos,sneg,ss,sx,sy,so⟩ := buf
    obtain ⟨a,arun,xv,ai,ar,as_,ac,ao⟩ := liftAt xs tape s D 26 10 W C P O X G w (by decide) (by decide) wg gb.x pre hk hh
      lc lw (by omega) coeff spos ss sx (by omega) mat vw
    have aBefore (j : ℕ) (lj : 30≤j) (bj : j<P) := ar j lj (Or.inl bj) (Or.inl (by omega))
    have preA : PrefixBank a K r D.length h C P O G := by
      cases pre; constructor <;> rw [ai _ (by decide) (by decide) (by decide)] <;> assumption
    obtain ⟨b,brun,yv,bi,br,bs,bc,bo⟩ := liftAt xs tape a D 27 11 V C P O Y G z (by decide) (by decide)
      ((ai _ (by decide) (by decide) (by decide)).trans vg) ((ai _ (by decide) (by decide) (by decide)).trans gb.y)
      preA hk hh lc lv (by omega) coeff sneg ss (by omega) (by omega) (MachineScoreGrid.matTransport aBefore lc coeff mat)
      (MachineScoreGrid.vecTransport aBefore lv sneg vz)
    have keep (j : ℕ) (hj : j<50) (n9 : j≠9) (n42 : j≠42) := (bi j hj n9 n42).trans (ai j hj n9 n42)
    have low (j : ℕ) (hj : 30≤j) (lt : j<P) := (br j hj (Or.inl lt) (Or.inl (by omega))).trans (aBefore j hj lt)
    have high (j : ℕ) (hi : A≤j) : b.reals j=s.reals j :=
      (br j (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (ar j (by omega) (Or.inr (by omega)) (Or.inr (by omega)))
    have matB : plane b A Z := by intro i j; unfold cell atCell; rw [high _ (by omega),high _ (by omega)]; exact acc i j
    have bX : Vector b X (lifted D hh w) := by
      intro i; unfold cell atCell; rw [br _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)),
        br _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact xv i
    have gbB : MachineGramUpdate.Input b (r*h) X Y A H G1 G2 G I := by
      cases gb; constructor <;> rw [keep _ (by decide) (by decide) (by decide)] <;> assumption
    obtain ⟨t,tc,run,cb,val,ti,tr,ts,tcoin,tout⟩ := MachineGramUpdate.execute xs tape b X Y A H G1 G2 G I _ _ Z cap invN gbB
      lh li hg ig g12 g2 (by omega) (by omega) ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      bX yv matB ((low _ lh (by omega)).trans hv) ((low _ li (by omega)).trans iv) hn
    refine ⟨t,_,Executes.no gate (arun.seq (brun.seq run)),?_,val,
      fun j hj n9 n42=>(ti j hj).trans (keep j (by omega) n9 n42),fun j lj lt n1 n2 ng=>(tr j lj n1 n2 ng (Or.inl (by omega))).trans (low j lj lt),
      fun j hj=>(tr j (by omega) (by omega) (by omega) (by omega) (Or.inr hj)).trans (high j (by omega)),
      ts.trans (bs.trans as_),tcoin.trans (bc.trans ac),tout.trans (bo.trans ao)⟩
    unfold cost; omega

end SeparatedGMM.MachineGramObservation
