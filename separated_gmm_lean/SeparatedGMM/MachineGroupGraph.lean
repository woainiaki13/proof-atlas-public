import SeparatedGMM.MachineGroupGraphRow
import SeparatedGMM.MachineSchedule

/-! Evaluate the stored trained predicate on the entire fresh panel and
materialize its loopless symmetric adjacency table for component traversal. -/
noncomputable section
namespace SeparatedGMM.MachineGroupGraph
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def init : List Assignment := [.copy 1420 1202,.copy 1422 379,.const 1424 0,.copy 1425 1201]
def one := Stmt.seq row (.seq (MachineNatural.add 1420 1200 1447) (.prim (.inc 1424) rfl))
def code := Stmt.seq (assignments init) (countdown 1425 one)
def cap {d X} (M : Model d X) (T : ℕ) := (rowCap M T+32*d+48)*T+40
abbrev fixed (z : ℕ) := fixedRow z ∧ z≠1420 ∧ z≠1424 ∧ z≠1425

structure Frame {d X T} {M : Model d X} (s t : State) (L : Layout M T) (n : ℕ) : Prop
    extends MachineBasinNearest.IO s t where
  ints : ∀ z,fixed z → t.ints z=s.ints z
  mem : ∀ z,30≤z → z<L.signal → outside L.adjacency n z → t.reals z=s.reals z

theorem execute {d X T n} (xs : List Bool) (tape : Tape d n) (s : State) (M : Model d X)
    (L : Layout M T) (Y : Fin T → Point d) (reg : Registers L s) (bank : Bank L Y s)
    [DecidableRel (EdgePanel.graph M.test Y).Adj] :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap M T ∧ Frame s t L (T*T) ∧
      (∀ i j : Fin T,t.reals (L.adjacency+i.val*T+j)=MachineAnnulusAdjacency.edge (EdgePanel.graph M.test Y) i j) := by
  let inv (i : ℕ) (u : State) := Frame s u L (i*T) ∧ u.ints 1420=L.panel+i*d ∧
    u.ints 1422=L.adjacency+i*T ∧ u.ints 1424=i ∧
    (∀ z : Fin T,z.val < i → ∀ j : Fin T,u.reals (L.adjacency+z.val*T+j.val)=mark M Y z j)
  let a := assigned s init
  have initial : inv 0 a := by
    refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,?_,fun _ _ _ _=>rfl⟩,?_,?_,rfl,by simp⟩
    · intro z hz
      rcases hz with ⟨h,n0,n4,n5⟩
      simp [a,init,assigned,Assignment.act,setI,write,n0,n4,n5,h.1.2.2.1]
    · simpa [a,init,assigned,Assignment.act,setI,write] using reg.panel
    · simpa [a,init,assigned,Assignment.act,setI,write] using reg.graph
  have each (i : ℕ) (hi : i<T) (u : State) (ok : inv i u) (_ : u.ints 1425=T-i) :
      ∃ t c, Executes xs tape one (setI u 1425 (T-(i+1))) t c ∧ c≤rowCap M T+32*d+24 ∧
        inv (i+1) t ∧ t.ints 1425=T-(i+1) := by
    let ix : Fin T := ⟨i,hi⟩
    let q := setI u 1425 (T-(i+1))
    obtain ⟨fr,px,py,pi,prev⟩ := ok
    have qi (z : ℕ) (ne : z≠1425) : q.ints z=u.ints z := by simp [q,setI,write,ne]
    have keep (z : ℕ) (hz : fixed z) := (qi z hz.2.2.2).trans (fr.ints z hz)
    have rr := reg.transfer (fun z hz=>keep z (by unfold fixed fixedRow fixedCell fixedDecision fixedPair; omega))
    have bk := bank.transfer (t:=q) (fun z zl zh=>fr.mem z zl (by have := L.adjEnd; omega) (Or.inl zh))
    obtain ⟨v,c,ev,bc,val,out,rv⟩ := rowExec xs tape q M L Y ix rr bk px pi py
    obtain ⟨w,ew,wp,wi,wd⟩ := MachineNatural.addExec xs tape 1420 1200 1447 v (by decide)
    let t := setI w 1424 (w.ints 1424+1)
    have et : Executes xs tape (.prim (.inc 1424) rfl) w t 8 := .prim rfl
    have dim := (rv.ints 1200 (by decide)).trans rr.dim
    rw [dim] at ew wp
    have mem (z : ℕ) (zl : 30≤z) (zh : z<L.signal) (om : outside (L.adjacency+i*T) T z) :
        t.reals z=u.reals z := (congrFun wd.1 z).trans (rv.mem z zl zh om)
    have lo := L.panelLo
    have pe := L.panelEnd
    have ae := L.adjEnd
    have end_ := Nat.mul_le_mul_right T hi
    rw [Nat.succ_mul] at end_
    refine ⟨t,_,ev.seq (ew.seq et),by omega,⟨⟨fr.toIO.trans (show MachineBasinNearest.IO u t from
      ⟨wd.2.2.1.trans rv.samples,wd.2.2.2.1.trans rv.coins,wd.2.2.2.2.trans rv.output,wd.2.1.trans rv.inputPos⟩),
      ?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
    · intro z hz
      have ne : z≠1447 := hz.1.1.2.2.2
      simp [t,setI,write,hz.2.2.1,wi z ne hz.2.1,rv.ints z hz.1,keep z hz]
    · intro z zl zh om
      unfold outside at om
      rw [Nat.succ_mul] at om
      exact (mem z zl zh (by unfold outside; omega)).trans (fr.mem z zl zh (by unfold outside; omega))
    · simp [t,setI,write,wp,rv.ints 1420 (by decide),qi 1420 (by decide),px,Nat.succ_mul,Nat.add_assoc]
    · simp [t,setI,write,wi 1422 (by decide) (by decide),out,ix,Nat.succ_mul,Nat.add_assoc]
    · simp [t,setI,write,wi 1424 (by decide) (by decide),rv.ints 1424 (by decide),qi 1424 (by decide),pi]
    · intro z hz j
      by_cases eq : z.val=i
      · have vv := (congrFun wd.1 (L.adjacency+i*T+j.val)).trans (val j)
        simpa only [show z=ix from Fin.ext eq] using vv
      have old := Nat.mul_le_mul_right T (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at old
      exact (mem _ (by omega) (by have := j.isLt; omega) (Or.inl (by have := j.isLt; omega))).trans (prev z (by omega) j)
    · simp [t,setI,write,wi 1425 (by decide) (by decide),rv.ints 1425 (by decide),q]
  have ac : a.ints 1425=T := reg.count
  obtain ⟨t,c,run,bc,⟨fr,_,_,_,vals⟩,_⟩ := MachineAffineGram.boundedCountdown xs tape one 1425 T
    (rowCap M T+32*d+24) inv each 0 (Nat.zero_le _) a initial (by simpa using ac)
  refine ⟨t,_,(assignmentsExec xs tape init s).seq run,?_,fr,?_⟩
  · change 32+c≤_
    simp only [Nat.sub_zero] at bc
    unfold cap
    rw [show rowCap M T+32*d+24+24=rowCap M T+32*d+48 by omega] at bc
    omega
  · intro i j
    rw [vals i i.isLt j]
    by_cases eq : i=j
    · simp [mark,tested,eq,MachineAnnulusAdjacency.edge,EdgePanel.graph]
    · simp [mark,tested,eq,MachineAnnulusAdjacency.edge,EdgePanel.graph]

/-- One polynomial credit expression in dimension, signal dimension, screening
dimension, number of screening centers, tensor width, depth, grid size and
panel size, in that order. -/
def costExpr {v} (d r m H K n q T : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  let plus := @MachineSchedule.Expr.plus v
  let mul := @MachineSchedule.Expr.times v
  let c := @MachineSchedule.Expr.nat v
  let sq := plus (mul (c (MachineRealFold.cost MachineRealFold.sqDist+24)) m) (c 48)
  let mask := plus (plus (mul (c 2) sq) (mul (c 32) m)) (c 96)
  let stride := mul (c 2) (mul (mul (mul n K) r) K)
  let column := plus (mul (plus (mul (c (MachineTensorCell.cost+88)) K) (c 96)) r) (c 104)
  let level := plus (mul (plus column (c 24)) K) (c 32)
  let work := plus (plus (plus (c 104) (plus (mul (c 112) K) (c 56)))
    (plus (mul (plus level (c 24)) n) (c 8))) (plus (mul (c (MachineTensorNorm.stepCost+24)) K) (c 56))
  let grid := plus (plus work (c 40)) (mul (c 32) stride)
  let test := plus (plus (plus (plus sq (mul mask H)) (mul (c (MachineTensorNorm.stepCost+24)) r))
    (mul (plus grid (c 24)) q)) (c 160)
  let single := plus (plus (plus (mul (c 152) r) (c 88)) (c 152)) test
  let cell_ := plus (plus single (mul (c 32) d)) (c 96)
  let row_ := plus (mul (plus cell_ (c 24)) T) (c 40)
  plus (mul (plus (plus row_ (mul (c 32) d)) (c 48)) T) (c 40)

def sizes {d X} (M : Model d X) (T : ℕ) : Fin 8 → ℕ := ![d,M.r,M.m,M.H,M.width,M.n,M.J+1,T]
def publicCost : MachineSchedule.Expr 8 :=
  costExpr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

theorem publicCostEval {d X} (M : Model d X) (T : ℕ) : publicCost.eval (sizes M T)=cap M T := rfl

theorem costPolynomial : ∃ B e : ℕ,∀ d X (M : Model d X) T S, 1≤S → (∀ j,sizes M T j≤S) →
    cap M T≤B*S^e := by
  obtain ⟨B,e,ok⟩ := MachineSchedule.polynomialBound publicCost
  exact ⟨B,e,fun _ _ M T S hs h=>(publicCostEval M T) ▸ ok S (sizes M T) hs h⟩

end SeparatedGMM.MachineGroupGraph
