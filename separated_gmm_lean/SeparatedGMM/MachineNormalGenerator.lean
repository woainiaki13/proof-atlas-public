import SeparatedGMM.MachineTapeScales
import SeparatedGMM.MachineFrame

/-! One finite register program realizes the whole joint Gaussian tape from the
card's actual samples and fair bits. The root multiplier is fixed in the code.
All input-dependent arithmetic, addresses and guards are executed at runtime. -/
namespace SeparatedGMM.MachineNormalGenerator
open Machine MachineCompiler MachineSchedule MachinePublicTape MachineTapePilotSetup MachineTapeScales
  MachineGaussianBatch MachineTapeLayout TapeLayout

def afterCounts := Stmt.seq loadPilot (.seq convertInts (.seq setScales batch))
def code (A : ℕ) := Stmt.seq (countsCmd A) afterCounts

/-- Polynomial expression bounding all register instructions in the generator. -/
def budget (A : ℕ) : Expr 7 :=
  let D : Expr 7 := .var 0
  let k : Expr 7 := .var 1
  let R : Expr 7 := .var 3
  let Q : Expr 7 := .var 6
  let m : Expr 7 := .times (.nat 34000) k
  let L := reindex inputReg rejectCount
  let root := reindex inputReg (rootCount A)
  let den := reindex inputReg denominator
  let fac := Expr.times (.times (.nat 800000000) k) R
  let read := Expr.plus (.nat 40) (.times (.nat 4) D)
  let pilot := Expr.plus (.times read (.plus m m)) (.times (.nat 80) m)
  let casts := Expr.times (.nat 32) (.plus (.plus root den) fac)
  let scalar := Expr.plus (.plus (.times read (.plus L L)) (.times (.nat 80) L))
    (.plus (.times (.nat 56) (.times root root)) (.nat 248))
  .plus (costList (table A)) (.plus pilot (.plus casts (.plus (.times scalar Q) (.nat 376))))

theorem budgetEq (A : ℕ) (x : Fin 7 → ℕ) :
    let d := x 0
    let k := x 1
    let R := x 3
    let Q := x 6
    let root := GaussianTape.rootCount A k R Q
    let L := GaussianTape.rejectCount k Q
    (budget A).eval x=(costList (table A)).eval x+
      ((40+4*d)*(34000*k+34000*k)+80*(34000*k))+
      32*(root+GaussianTape.epsDen Q+800000000*k*R)+(MachineGaussian.cost d root L+184)*Q+376 := by
  dsimp only
  simp [budget,Expr.eval,inputReg,denominator,GaussianTape.epsDen,MachineGaussian.cost]
  ring

theorem generatorExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A k R Q : ℕ)
    (hk : 0<k) (hd : 0<d) (hR : 0<R) (hA : 0<A)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rR : s.ints 3=R) (rQ : s.ints 6=Q)
    (sc : s.samples=0) (bc : s.coins=0)
    (ho : nObs k Q (GaussianTape.rejectCount k Q)≤n) (hb : nBits Q (GaussianTape.rootCount A k R Q)≤n) :
    let root := GaussianTape.rootCount A k R Q
    let L := GaussianTape.rejectCount k Q
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤(budget A).eval (fun i => s.ints i) ∧
      (∀ i : Fin Q, t.reals (30+i)=GaussianTape.output hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q)
        (layout k Q L root ho hb (history tape)) i) ∧
      t.samples=nObs k Q L ∧ t.coins=nBits Q root ∧ t.outputRev=s.outputRev ∧ (∀ j<7, t.ints j=s.ints j) := by
  intro root L
  obtain ⟨a,c₁,ha,e₁,ca,ia,da⟩ := countsExec xs tape A k R Q hk s rk rR rQ
  have sa : a.samples=0 := da.2.2.1.trans sc
  have ba : a.coins=0 := da.2.2.2.1.trans bc
  have cap : a.samples+(34000*k+34000*k)≤n := by unfold nObs at ho; omega
  obtain ⟨b,hb',cb,vp,sb,bb,ob⟩ := pilotExec xs tape a A k R Q hk hd ca cap
  have pilot : b.reals 1=GaussianTape.pilot hk ⟨0,hd⟩ (layout k Q L root ho hb (history tape)).1 := by
    rw [pilotLayout,vp]
    congr 1
    funext i
    simp [MachinePilot.observations,sa]
  obtain ⟨v,hv,cv,vr,vD,vF,v1,vp,sv,bv,ov⟩ := convertExec xs tape b k R Q A cb
  obtain ⟨w,c₂,hw,wbound,cw,storage,sw,bw,ow⟩ := scalesExec xs tape v k R Q A cv hk hR vr vD vF v1
  rw [vp,pilot] at storage
  have hr : 0<root := by dsimp [root,GaussianTape.rootCount,GaussianTape.cdfBase,GaussianTape.epsDen]; positivity
  have he := (GaussianTape.schedule A k R Q hA hk hR).1.le
  have ws : w.samples=34000*k+34000*k := by rw [sw,sv,sb,sa,zero_add]
  have wb : w.coins=0 := bw.trans (bv.trans (bb.trans ba))
  obtain ⟨t,c₃,ht,tb,values,ts,tc,tout⟩ := canonicalBatch xs tape k Q L root R (30+Q) hk hd hr
    (GaussianTape.eta Q) he ho hb w ws wb cw.count (by rw [cw.ptr]; decide) (by rw [cw.ptr]) storage
  let tail := hb'.seq (hv.seq (hw.seq ht))
  refine ⟨t,_,ha.seq tail,?_,?_,ts,tc,tout.trans (ow.trans (ov.trans (ob.trans da.2.2.2.2))),?_⟩
  · change c₁+((40+4*d)*(34000*k+34000*k)+80*(34000*k)+104+
      (32*(root+GaussianTape.epsDen Q+800000000*k*R)+144+(c₂+c₃)))≤_
    rw [e₁,budgetEq]
    change _ ≤ (costList (table A)).eval (fun i => s.ints i)+
      ((40+4*s.ints 0)*(34000*s.ints 1+34000*s.ints 1)+80*(34000*s.ints 1))+
      32*(GaussianTape.rootCount A (s.ints 1) (s.ints 3) (s.ints 6)+GaussianTape.epsDen (s.ints 6)+800000000*s.ints 1*s.ints 3)+
      (MachineGaussian.cost (s.ints 0) (GaussianTape.rootCount A (s.ints 1) (s.ints 3) (s.ints 6))
        (GaussianTape.rejectCount (s.ints 1) (s.ints 6))+184)*s.ints 6+376
    rw [rd,rk,rR,rQ]
    dsimp only [root,L] at tb ⊢
    omega
  · simpa [cw.ptr] using values
  · intro j hj
    exact (MachineFrame.intsKeep tail (lo:=7) (by decide) hj).trans (ia j (by omega))

end SeparatedGMM.MachineNormalGenerator
