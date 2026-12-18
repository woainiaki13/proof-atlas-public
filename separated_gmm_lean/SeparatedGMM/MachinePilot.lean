import SeparatedGMM.MachineMin
import SeparatedGMM.GaussianTape

/-! Realize the common Gaussian simulation pilot on consecutive observations
from the card's actual sample tape. All scratch locations lie below the array. -/
namespace SeparatedGMM.MachinePilot
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineSamples MachineMin

/-- Each scan includes the first pair, whose discrepancy also initializes the accumulator. -/
def code := Stmt.seq (readFirst 16 17) (.seq distance
  (.seq (.prim (.copy 23 22) rfl) scan))

private theorem leFold (x seed : ℝ) (l : List ℝ) :
    x ≤ foldMin seed l ↔ x≤seed ∧ ∀ z∈l, x≤z := by
  induction l generalizing seed with
  | nil => simp [foldMin]
  | cons z l ih => simp [foldMin,ih,and_assoc]

theorem foldMinimum {m : ℕ} (hm : 0<m) (f : Fin m → ℝ) :
    foldMin (f ⟨0,hm⟩) (List.ofFn f) =
      Finset.univ.inf' ⟨⟨0,hm⟩,Finset.mem_univ _⟩ f := by
  have self := (leFold (foldMin (f ⟨0,hm⟩) (List.ofFn f)) (f ⟨0,hm⟩) (List.ofFn f)).mp le_rfl
  apply le_antisymm
  · apply Finset.le_inf'; intro j _; exact self.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · apply (leFold ..).2
    constructor
    · exact Finset.inf'_le _ (Finset.mem_univ _)
    · intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      exact Finset.inf'_le _ (Finset.mem_univ _)

def observations {d n} (tape : Tape d n) (start m : ℕ) (cap : start+m≤n) (i : Fin m) : Point d :=
  tape.observations ⟨start+i,by omega⟩

structure Frame (s t : State) (base : ℕ) : Prop where
  ints : ∀ j, j≠16 → j≠17 → j≠20 → j≠21 → j≠24 → t.ints j=s.ints j
  reals : ∀ j, j<base → j≠s.ints 22 → j≠s.ints 23 → t.reals j=s.reals j

theorem runPilot {d n} (xs : List Bool) (tape : Tape d n) (s : State) (m base : ℕ)
    (hd : 0<d) (hm : 0<m) (cap : s.samples+(m+m)≤n)
    (readCount : s.ints 16=m+m) (readPtr : s.ints 17=base)
    (leftPtr : s.ints 20=base) (rightPtr : s.ints 21=base+m)
    (scanCount : s.ints 24=m) (tmp : s.ints 22 < base) (acc : s.ints 23<base)
    (diff : s.ints 23≠s.ints 22) :
    let z := observations tape s.samples (m+m) cap
    let f (i : Fin m) := |(ScalePilot.makePairs z i).1 ⟨0,hd⟩-(ScalePilot.makePairs z i).2 ⟨0,hd⟩|
    ∃ t, Executes xs tape code s t ((40+4*d)*(m+m)+80*m+48) ∧
      realReg t 23=Finset.univ.inf' ⟨⟨0,hm⟩,Finset.mem_univ _⟩ f ∧
      t.samples=s.samples+(m+m) ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ Frame s t base := by
  intro z f
  obtain ⟨a,ha,read,areal,_,_,ai,as_,ac,ao⟩ := readFirstExec xs tape 16 17 (m+m) s
    (by decide) hd readCount cap
  have addr (j : ℕ) (h : j≠17) (h' : j≠16) := ai j h h'
  have a20 : a.ints 20=base := (addr 20 (by decide) (by decide)).trans leftPtr
  have a21 : a.ints 21=base+m := (addr 21 (by decide) (by decide)).trans rightPtr
  have a22 := addr 22 (by decide) (by decide)
  have a23 := addr 23 (by decide) (by decide)
  have a24 : a.ints 24=m := (addr 24 (by decide) (by decide)).trans scanCount
  have get (i : Fin m) :
      |a.reals (base+i)-a.reals (base+m+i)| = f i := by
    unfold f ScalePilot.makePairs
    have left := read (Fin.castAdd m i)
    have right := read (Fin.natAdd m i)
    simp only [readPtr] at left right
    simpa +arith [observations,z] using congrArg₂ (fun x y : ℝ => |x-y|) left right
  obtain ⟨b,hb,bi,br,bs,bc,bo⟩ := distanceExec xs tape a
  let c := setR b 23 (realReg b 22)
  have hc : Executes xs tape (.prim (.copy 23 22) rfl) b c 8 := .prim rfl
  have ci (j : ℕ) : c.ints j=a.ints j := congrFun bi j
  have csep : c.ints 23≠c.ints 22 := by simpa [ci,a23,a22] using diff
  have safe (i : Fin m) : c.ints 20+i≠c.ints 22 ∧ c.ints 20+i≠c.ints 23 ∧
      c.ints 21+i≠c.ints 22 ∧ c.ints 21+i≠c.ints 23 := by rw [ci,ci,ci,ci,a20,a21,a22,a23]; omega
  have keep (v : ℕ) (hv : base≤v) : c.reals v=a.reals v := by
    change write b.reals (b.ints 23) _ v=_
    rw [bi,br]
    simp [write,a23,a22,show v≠s.ints 23 by omega,show v≠s.ints 22 by omega]
  have first : realReg c 23 = f ⟨0,hm⟩ := by
    have h : realReg c 23=|realReg a 20-realReg a 21| := by simp [realReg,c,setR,write,bi,br]
    rw [h]
    simpa [realReg,a20,a21] using get ⟨0,hm⟩
  obtain ⟨t,hs,val,tr,ti,ts,tc,to_⟩ := scanExec xs tape m c ((ci _).trans a24) csep safe
  refine ⟨t,?_,?_,ts.trans (bs.trans as_),tc.trans (bc.trans ac),to_.trans (bo.trans ao),?_,?_⟩
  · convert ha.seq (hb.seq (hc.seq hs)) using 1; ring
  · rw [val,first,←foldMinimum hm f]
    congr 2
    funext j
    rw [ci,ci,a20,a21,keep _ (by omega),keep _ (by omega)]
    exact get j
  · intro j h16 h17 h20 h21 h24
    exact (ti j h20 h21 h24).trans ((ci j).trans (ai j h17 h16))
  · intro j hj h22 h23
    rw [tr j (by rwa [ci,a22]) (by rwa [ci,a23])]
    change write b.reals (b.ints 23) _ j=_
    rw [bi,br]
    simp [write,a22,a23,h22,h23,areal j (Or.inl (show j<s.ints 17 by rwa [readPtr]))]

/-- The observable statistic on the source sample tape is the exact pilot in
the previously proved total-variation theorem. -/
theorem simulatorPilotExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k base : ℕ)
    (hk : 0<k) (hd : 0<d)
    (cap : s.samples+(34000*k+34000*k)≤n)
    (readCount : s.ints 16=34000*k+34000*k) (readPtr : s.ints 17=base)
    (leftPtr : s.ints 20=base) (rightPtr : s.ints 21=base+34000*k)
    (scanCount : s.ints 24=34000*k) (tmp : s.ints 22<base) (acc : s.ints 23<base)
    (diff : s.ints 23≠s.ints 22) :
    ∃ t, Executes xs tape code s t ((40+4*d)*(34000*k+34000*k)+80*(34000*k)+48) ∧
      realReg t 23 = GaussianTape.pilot hk ⟨0,hd⟩ (observations tape s.samples _ cap) ∧
      t.samples=s.samples+(34000*k+34000*k) ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ Frame s t base :=
  runPilot xs tape s (34000*k) base hd (by positivity) cap readCount readPtr leftPtr rightPtr
    scanCount tmp acc diff

end SeparatedGMM.MachinePilot
