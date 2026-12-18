import SeparatedGMM.MachineAffineHistory
import SeparatedGMM.MachineAffinePadding
import SeparatedGMM.MachineAffineSpatial

/-! The full thin-branch affine reference reader on the card's two input streams.
Its output buffers coincide with the two fields of the mathematical reference. -/
namespace SeparatedGMM.MachineAffineThin
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineNormalProgram
open MachineAffineSchedule MachineAffinePadding MachineAffineHistory MachineAffineSpatial
open TapeLayout MachineTapeLayout

def generate (A : ℕ) := Stmt.seq (compileExpr 6 Q) (.seq (clear 5) (MachineNormalGenerator.code A))
def code (A : ℕ) := Stmt.seq (generate A) (.seq (pad A) (.seq MachineAffineObserved.code MachineAffineSpatial.code))
def generationFuel (A : ℕ) : Expr 5 := .plus Q.cost (.plus (.nat 8) (substitute (extendExpr Q) (MachineNormalGenerator.budget A)))
def fuel (A : ℕ) (x : Fin 5 → ℕ) := (generationFuel A).eval x+(padCost A).eval x+
  MachineAffineObserved.cost x+MachineAffineSpatial.fuel x

private theorem restrictFit {m k d N} (h : m≤d) (l : m≤k) (p : k≤d) (e : m=k)
    (sc R : ℕ) (X : AffineFit.Draws d N) (G : AffineFit.Seed d k) (i : Fin m) :
    AffineFit.fit h sc R X (fun j z => G j (z.castLE l)) i =
      AffineFit.fit p sc R X G (i.castLE l) := by subst m; rfl

structure ReferenceOut (t : State) {d k p : ℕ} (N : ℕ) (P : AffineFit.Plane d p) : Prop where
  origin : ∀ j : Fin d,t.reals (means d k N+j)=P.1 j
  basis_ : ∀ i : Fin p,∀ j : Fin d,t.reals (basis d k N+i.val*d+j)=P.2 i j

theorem generateExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ) (x : Fin 5 → ℕ)
    (hA : 0<A) (hk : 0<x 1) (hd : 0<d) (hR : 0<x 3) (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j)
    (sc : s.samples=0) (bc : s.coins=0)
    (ho : (obsPoly Q).eval x≤n) (hb : (bitsPoly A Q).eval x≤n) :
    let q := d*(x 1)
    let l := GaussianTape.rejectCount (x 1) q
    let root := GaussianTape.rootCount A (x 1) (x 3) q
    let obs : nObs (x 1) q l≤n := by simpa only [obsPolyEq,Q,Expr.eval,rd] using ho
    let bits : nBits q root≤n := by simpa only [bitsPolyEq,Q,Expr.eval,rd] using hb
    ∃ t c, Executes xs tape (generate A) s t c ∧ c≤(generationFuel A).eval x ∧
      (∀ i : Fin q, t.reals (30+i)=GaussianTape.output hk ⟨0,hd⟩ (x 3) root l q (GaussianTape.eta q)
        (layout (x 1) q l root obs bits (history tape)) i) ∧
      t.samples=(obsPoly Q).eval x ∧ t.coins=(bitsPoly A Q).eval x ∧
      (∀ j : Fin 5, t.ints j=x j) ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro q l root obs bits
  obtain ⟨a,ha,v,ai,ad⟩ := compileExprExec xs tape Q 6 (by decide) x s regs
  let b := setI a 5 0
  have hclear : Executes xs tape (clear 5) a b 8 := .prim rfl
  have bi (j : Fin 5) : b.ints j=x j := by
    simpa [b,setI,write,show j.val≠5 by omega] using (ai j (by omega)).trans (regs j)
  have b6 : b.ints 6=Q.eval x := by simpa [b,setI,write] using v
  have bq : b.ints 6=q := by simpa only [Q,Expr.eval,rd] using b6
  obtain ⟨t,c,g,cap,vs,ts,tc,out,keep⟩ := MachineNormalGenerator.generatorExec xs tape b A (x 1) (x 3) q
    hk hd hR hA ((bi 0).trans rd) (bi 1) (bi 3) bq (ad.2.2.1.trans sc) (ad.2.2.2.1.trans bc) obs bits
  have ext : (fun j : Fin 7=>b.ints j)= extVars x (Q.eval x) := by
    funext j
    fin_cases j
    all_goals first | exact bi 0 | exact bi 1 | exact bi 2 | exact bi 3 | exact bi 4 | exact b6 | rfl
  rw [ext] at cap
  refine ⟨t,_,ha.seq (hclear.seq g),?_,vs,?_,?_,fun j=>(keep j (by omega)).trans (bi j),
    out.trans ad.2.2.2.2,?_⟩
  · simp only [generationFuel,Expr.eval,substituteEval,extEval]; omega
  · simpa only [obsPolyEq,Q,Expr.eval,rd] using ts
  · simpa only [bitsPolyEq,Q,Expr.eval,rd] using tc
  · have pos := MachineAffineFrame.inputPos g (by rfl)
    exact pos.trans ad.2.1

private theorem originChange {d n m m' st} (tape : Tape d n) (eq : m=m') (p : st+m≤n) (q : st+m'≤n) :
    AffineFit.origin (MachineAffineBatch.rows tape st m p) = AffineFit.origin (MachineAffineBatch.rows tape st m' q) := by
  subst m'; rfl

private theorem covarianceChange {d n m m' st} (tape : Tape d n) (eq : m=m') (p : st+m≤n) (q : st+m'≤n) :
    AffineFit.covariance (MachineAffineBatch.rows tape st m p) = AffineFit.covariance (MachineAffineBatch.rows tape st m' q) := by
  subst m'; rfl

/-- The fitted reference uses every coordinate of its actual unlabeled sample
and every public sketch coordinate, with the rank-deficient branch included. -/
theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ) (x : Fin 5 → ℕ)
    (hA : 0<A) (hk : 0<x 1) (hd : 0<d) (hs : 0<x 2) (hR : 0<x 3)
    (thin : x 1<d) (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j)
    (sc : s.samples=0) (bc : s.coins=0)
    (cap : AffineFit.seedSize A (x 1) d (x 3) + AffineSampling.sampleSize (x 1) d (x 2) (x 3)≤n) :
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let S := AffineFit.seedSize A (x 1) d (x 3)
    let h := reordered N S cap (history tape)
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤fuel A x ∧
      ReferenceOut (k:=x 1) t N (AffineFit.reference A (x 1) d (x 2) (x 3) hk hd h) ∧
      t.samples=S+N ∧ t.coins=S+N ∧ (∀ j : Fin 5,t.ints j=x j) ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N S h
  let params := AffineFit.input A (x 1) d (x 2) (x 3) hk hd h
  let G := params.2
  let X := params.1
  have count : batchCount.eval x=N := by simpa only [rd] using countEq x
  have countPos : 0<batchCount.eval x := by
    rw [count]; dsimp [N,AffineSampling.sampleSize,AffineSampling.groupSize,AffineSampling.toleranceDen]; positivity
  have lengths : (obsPoly Q).eval x+(bitsPoly A Q).eval x=S := by
    simp only [obsPolyEq,bitsPolyEq,Q,Expr.eval,rd,S,AffineFit.seedSize]
  have whole : (obsPoly Q).eval x+(bitsPoly A Q).eval x+batchCount.eval x≤n := by
    rw [lengths,count]; exact cap
  have obs : (obsPoly Q).eval x≤n := by omega
  have bits : (bitsPoly A Q).eval x≤n := by omega
  obtain ⟨a,c₁,ha,f₁,coordinates,as_,ac,ai,ao,ap⟩ := generateExec xs tape s A x hA hk hd hR rd regs sc bc obs bits
  obtain ⟨b,hb,bs,bc',br,bi,bo,bp⟩ := padExec xs tape A a x ai rd as_ ac whole
  rw [lengths] at bs bc'
  have capB : b.samples+batchCount.eval x≤n := by rw [bs,count]; exact cap
  obtain ⟨u,hu,origin,matrix,unchanged,ui,_,us,uc,uo,up⟩ := MachineAffineObserved.run xs tape b x bi rd hd countPos capB
  simp only [count] at origin matrix us
  have heads (ch : b.samples+N≤n) : MachineAffineBatch.rows tape b.samples N ch=X := by
    funext i
    change tape.observations _ = (AffineFit.input A (x 1) d (x 2) (x 3) hk hd h).1 i
    rw [MachineAffineBatch.historyDraws]
    change tape.observations _ = (reordered N S cap (history tape)).1 (Fin.castAdd S i)
    rw [headObs]
    apply congrArg tape.observations
    apply Fin.ext
    simp only [bs]
  have capN : b.samples+N≤n := by rwa [←count]
  rw [originChange tape count capB capN,heads] at origin
  rw [covarianceChange tape count capB capN,heads] at matrix
  have seed (i : Fin d) (j : Fin (x 1)) : u.reals (30+i.val*(x 1)+j)=G i j := by
    have sz := indexBound i j
    have small : 30+i.val*(x 1)+j.val < base d (x 1) := by unfold base; omega
    rw [unchanged _ (by omega) small,br _ small]
    have value := coordinates (⟨i.val*(x 1)+j.val,sz⟩ : Fin (d*(x 1)))
    have exact_ := seedAt A (x 2) (x 3) hk hd (history tape) cap i j
    rw [show 30+i.val*(x 1)+j.val=30+(i.val*(x 1)+j.val) by omega]
    exact value.trans exact_.symm
  have spatial := spatialExec xs tape u x thin.le rd hs hd
  rw [count] at spatial
  obtain ⟨t,c₂,ht,f₂,outputs,ti,ts,tc,to_,tp⟩ := spatial X G ui origin matrix seed
  have full : ¬d≤x 1 := by omega
  refine ⟨t,_,ha.seq (hb.seq (hu.seq ht)),?_,⟨?_,?_⟩,?_,?_,ti,to_.trans (uo.trans (bo.trans ao)),
    tp.trans (up.trans (bp.trans ap))⟩
  · unfold fuel; omega
  · intro j
    simpa only [AffineFit.reference,if_neg full] using outputs.origin j
  · intro i j
    simp only [AffineFit.reference,if_neg full]
    rw [restrictFit _ _ thin.le (Nat.min_eq_right thin.le)]
    exact outputs.basis_ (i.castLE (Nat.min_le_right d (x 1))) j
  · rw [ts,us,bs]
  · rw [tc,uc,bc',count]

private def spatialBound : Expr 5 :=
  let D : Expr 5 := .var 0
  let k : Expr 5 := .var 1
  let move := Expr.plus (.times (.plus (.times (.plus (.nat 56) (.times (.nat 32) k)) D) (.nat 56)) k) (.nat 8)
  .plus (.plus (.plus (costList MachineAffineSpatial.table) move) (.nat 104)) (MachineAffinePowerFit.capExpr D k stepCount)

private theorem spatialEq (x : Fin 5 → ℕ) : spatialBound.eval x=MachineAffineSpatial.fuel x := by
  simp [spatialBound,MachineAffineSpatial.fuel,Expr.eval,MachineAffinePowerFit.capExprEval]

/-- All data-dependent checks have a deterministic common polynomial bound. -/
theorem fuelPolynomial (A : ℕ) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → fuel A x≤B*T^a := by
  let e : Expr 5 := .plus (.plus (generationFuel A) (padCost A)) spatialBound
  obtain ⟨B,a,rest⟩ := polynomialBound e
  obtain ⟨C,b,emp⟩ := MachineAffineObserved.costPolynomial
  refine ⟨B+C,max a b,?_⟩
  intro T x ht hx
  have u := (rest T x ht hx).trans (Nat.mul_le_mul_left B (pow_le_pow_right₀ ht (le_max_left a b)))
  have v := (emp T x ht hx).trans (Nat.mul_le_mul_left C (pow_le_pow_right₀ ht (le_max_right a b)))
  simp only [e,Expr.eval,spatialEq] at u
  unfold fuel; rw [Nat.add_mul]; omega
end SeparatedGMM.MachineAffineThin
