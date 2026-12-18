import SeparatedGMM.MachineTrainingRowsFrame
import SeparatedGMM.MachinePublicTape

/-! Public row-major address calculations for the training views. The integer
ports 1700–1714 describe the batch; 1715 is the row index. -/
namespace SeparatedGMM.MachineTrainingRowsPorts
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineNatural MachineSchedule MachinePublicTape
open MachineViewPart MachinePhysicalViews
variable {D obs p r m H N : ℕ}

structure Arena (p r m H N : ℕ) where
  rotated : ℕ
  noise : ℕ
  gain : ℕ
  inv : ℕ
  centers : ℕ
  radii : ℕ
  limit : ℕ
  tags : ℕ
  plus : ℕ
  minus : ℕ
  rotatedLo : 30≤rotated
  noiseLo : 30≤noise
  gainLo : 30≤gain
  invLo : 30 ≤ inv
  centersLo : 30≤centers
  radiiLo : 30≤radii
  limitLo : 30≤limit
  rotEnd : rotated+N*(p+p)≤tags
  noiseEnd : noise+N*(r+r)≤tags
  gainEnd : gain<tags
  invEnd : inv<tags
  centerEnd : centers+H*m≤tags
  radiusEnd : radii+H≤tags
  limitEnd : limit<tags
  tagEnd : tags+N≤plus
  plusEnd : plus+N*(2*r)≤minus

def geometry (L : Arena p r m H N) : Fin 15 → ℕ :=
  ![p,r,m,H,N,L.rotated,L.noise,L.gain,L.inv,L.centers,L.radii,L.limit,L.tags,L.plus,L.minus]
def vals (L : Arena p r m H N) (i : ℕ) (j : Fin 16) : ℕ := if h : j.val<15 then geometry L ⟨j.val,h⟩ else i
def Fixed (L : Arena p r m H N) (s : State) := ∀ j : Fin 15,s.ints (1700+j.val)=geometry L j
def wires (i : Fin 16) : Fin 1716 := ⟨1700+i,by omega⟩

def x (L : Arena p r m H N) (i : ℕ) := L.rotated+i*(p+p)
def g (L : Arena p r m H N) (i : ℕ) := L.noise+i*(r+r)
def vplus (L : Arena p r m H N) (i : ℕ) := L.plus+i*(r+r)
def vminus (L : Arena p r m H N) (i : ℕ) := L.minus+i*(r+r)

def plans : List (Expr 16) :=
  let a : Fin 16 → Expr 16 := .var
  let r := a 1
  let X := (a 5).plus ((a 15).times ((a 0).plus (a 0)))
  let Y := X.plus (a 0)
  let G := (a 6).plus ((a 15).times (r.plus r))
  let W := (a 13).plus ((a 15).times (r.plus r))
  let V := (a 14).plus ((a 15).times (r.plus r))
  [r,X,Y,G,a 7,a 8,W,V,X.plus r,Y.plus r,G.plus r,a 2,X.plus (r.plus r),Y.plus (r.plus r),a 9,a 10,a 11,a 3,(a 12).plus (a 15)]
def links : List Assignment := [.copy 20 1740,.copy 21 1741,.copy 22 1742,.copy 23 1743,.copy 24 1744,
  .copy 25 1745,.copy 26 1746,.copy 27 1747,.copy 47 1748,.copy 48 1749,.copy 49 1750,.copy 30 1751,
  .copy 31 1752,.copy 32 1753,.copy 33 1754,.copy 34 1755,.copy 35 1756,.copy 36 1757,.copy 40 1758]
def code := Stmt.seq (compileList 1740 (plans.map (reindex wires))) (assignments links)
def cost (L : Arena p r m H N) (i : ℕ) := (costList plans).eval (vals L i)+8*links.length

private theorem costReindex {a b} (f : Fin a → Fin b) (e : Expr a) : (reindex f e).cost=reindex f e.cost := by
  induction e <;> simp [reindex,Expr.cost, *]
private theorem listCost {a b} (f : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,costReindex,ih,reindex]

structure MaskPorts (s : State) (L : Arena p r m H N) (i : ℕ) : Prop where
  mReg : s.ints 30=m
  xp : s.ints 31=x L i+(r+r)
  yp : s.ints 32=x L i+p+(r+r)
  cr : s.ints 33=L.centers
  rr : s.ints 34=L.radii
  lim : s.ints 35=L.limit
  cnt : s.ints 36=H
  tag : s.ints 40=L.tags+i

set_option maxHeartbeats 1200000 in
theorem run (xs : List Bool) (tape : Tape D obs) (s : State) (L : Arena p r m H N) (i : ℕ)
    (f : Fixed L s) (idx : s.ints 1715=i) :
    ∃ t, Executes xs tape code s t (cost L i) ∧
      Bank t r (x L i) (x L i+p) (g L i) L.gain L.inv (vplus L i) (vminus L i) ∧ MaskPorts t L i ∧
      (∀ j,j<20 ∨ 100≤j ∧ j<1740 → t.ints j=s.ints j) ∧ SameData s t := by
  obtain ⟨a,ea,read,keep,data⟩ := compileListExec xs tape (plans.map (reindex wires)) 1740
    (by decide) (fun z => s.ints z) s (fun _ => rfl)
  have inputs : (fun z : Fin 16 => s.ints (wires z))=vals L i := by
    funext z
    by_cases hz : z.val<15
    · simpa only [wires,vals,dif_pos hz] using f ⟨z.val,hz⟩
    · have last' : z.val=15 := by omega
      simpa only [wires,vals,dif_neg hz,last',Nat.reduceAdd] using idx
  rw [listCost,evalReindex,inputs] at ea
  have val (j : Fin 19) : a.ints (1740+j.val)=(plans.get j).eval (vals L i) := by
    have v := read (⟨j.val,by simpa [plans] using j.isLt⟩ : Fin (plans.map (reindex wires)).length)
    simpa only [List.get_eq_getElem,List.getElem_map,evalReindex,inputs] using v
  let t := assigned a links
  have et := assignmentsExec xs tape links a
  refine ⟨t,ea.seq et,?_,?_,?_,data.trans (assignedData links a)⟩
  · exact ⟨val 0,val 1,val 2,val 3,val 4,val 5,val 6,val 7,val 8,val 9,val 10⟩
  · exact ⟨val 11,val 12,val 13,val 14,val 15,val 16,val 17,val 18⟩
  · intro j h; have away (l : ℕ) (lo : 20≤l) (hi : l<100) : j≠l := by omega
    simp [t,links,assigned,Assignment.act,setI,write,away 20 (by decide) (by decide),away 21 (by decide) (by decide),away 22 (by decide) (by decide),away 23 (by decide) (by decide),away 24 (by decide) (by decide),away 25 (by decide) (by decide),away 26 (by decide) (by decide),away 27 (by decide) (by decide),away 47 (by decide) (by decide),away 48 (by decide) (by decide),away 49 (by decide) (by decide),away 30 (by decide) (by decide),away 31 (by decide) (by decide),away 32 (by decide) (by decide),away 33 (by decide) (by decide),away 34 (by decide) (by decide),away 35 (by decide) (by decide),away 36 (by decide) (by decide),away 40 (by decide) (by decide),keep j (by omega)]
end SeparatedGMM.MachineTrainingRowsPorts
