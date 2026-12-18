import SeparatedGMM.MachineTrainingRowsPhysical

/-! Compute physical row-panel addresses in the actual integer machine, once
per recursion level and scale. The controller supplies available integer port
numbers. Source ports can be shared with the Haar, grid and size controllers. -/
namespace SeparatedGMM.MachineTrainingRowsHeader
open Machine MachineCompiler MachineInput MachineNatural MachineGaussianBatch MachinePublicTape MachineSchedule
  MachineTrainingRowsPorts MachinePhysicalOffsets
variable {d n p r m H N : ℕ}

def gather (src : ℕ→ℕ) (len : ℕ) := (List.range len).map fun j => Assignment.copy (1650+j) (src j)

theorem gathered (src : ℕ→ℕ) (s : State) (len : ℕ) (apart : ∀ i<len,src i<1650 ∨ 1650+len≤src i) :
    let z := assigned s (gather src len)
    (∀ i<len,z.ints (1650+i)=s.ints (src i)) ∧ (∀ j,j<1650 ∨ 1650+len≤j → z.ints j=s.ints j) := by
  induction len with
  | zero => exact ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ len ih =>
    intro z; let b := assigned s (gather src len)
    have prev := ih (fun i hi=>by have := apart i (by omega); omega)
    have eq : z=setI b (1650+len) (b.ints (src len)) := by
      dsimp only [z,b,gather,assigned]; rw [List.range_succ,List.map_append,List.foldl_append]; rfl
    rw [eq]
    constructor
    · intro j hj; by_cases last : j=len
      · subst j; simp [setI,write]; exact prev.2 _ (by have := apart len (by omega); omega)
      · rw [show (setI b (1650+len) (b.ints (src len))).ints (1650+j)=b.ints (1650+j) by simp [setI,write,last]]
        exact prev.1 j (by omega)
    · intro j hj; simp [setI,write,show j≠1650+len by omega]; exact prev.2 _ (by omega)

/-- Standard size, Haar and inverse-scale ports are read directly. The caller
sets the mask, phase/depth and temporary output ports to match its layout. -/
def sources (m bins phase depth gain centers radii limit tags plus minus : ℕ) (i : ℕ) :=
  [1,1024,1042,m,bins,1030,1041,1032,phase,depth,1246,1241,gain,2006,centers,radii,limit,tags,plus,minus][i]?.getD 0

/-- Graph and training-stage layout joined to the native Haar/size/grid banks. -/
def physicalSources (phase : ℕ) := sources 1204 1205 phase 1604 1862 1206 1207 1208 1606 1607 1608

def vals (L : Arena p r m H N) (k levels tests phase depth rot normal : ℕ) : Fin 20→ℕ :=
  ![k,p,r,m,H,levels,N,tests,phase,depth,rot,normal,L.gain,L.inv,L.centers,L.radii,L.limit,L.tags,L.plus,L.minus]

def wires (i : Fin 20) : Fin 1670 := ⟨1650+i,by omega⟩

def table : List (Expr 20) :=
  let v : Fin 20 → Expr 20 := .var
  let pair := (v 6).times (.nat 2)
  let pairWidth := (v 6).times ((v 2).plus (v 2))
  let selected := ((.times (.nat 6800) (v 0) : Expr 20).plus ((v 8).times (((v 5).times pair).plus (v 7)))).plus ((v 9).times pair)
  let off := (((v 1).times (v 1)).plus ((v 8).times ((v 5).times pairWidth))).plus ((v 9).times pairWidth)
  [v 1,v 2,v 3,v 4,v 6,(v 10).plus (selected.times (v 1)),(v 11).plus off,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19]

def calculate :=  compileList 1700 (table.map (reindex wires))
def code (src : ℕ→ℕ) := Stmt.seq (assignments (gather src 20)) calculate
def charge (x : Fin 20→ℕ) := 160+(costList table).eval x

private theorem reCost {a b} (f : Fin a → Fin b) (e : Expr a) : (reindex f e).cost=reindex f e.cost := by
  induction e <;> simp [reindex,Expr.cost, *]
private theorem listCost {a b} (f : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reCost,ih,reindex]

set_option maxHeartbeats 1500000 in
theorem execute (xs : List Bool) (tape : Tape d n) (s : State) (L : Arena p r m H N) (src : ℕ→ℕ)
    (k levels tests phase depth rot normal : ℕ)
    (apart : ∀ i<20, src i<1650 ∨ 1670≤src i)
    (bank : ∀ i : Fin 20,s.ints (src i)=vals L k levels tests phase depth rot normal i)
    (xr : L.rotated=rot+trainPoint k levels N tests phase depth 0 0*p)
    (ng : L.noise=normal+perturbation p r levels N phase depth 0 0) :
    ∃ t,Executes xs tape (code src) s t (charge (vals L k levels tests phase depth rot normal)) ∧
      Fixed L t ∧ (∀ i : ℕ, i < 1650 ∨ (1670 ≤ i ∧ i < 1700) ∨ 1740 ≤ i → t.ints i=s.ints i) ∧ SameData s t := by
  let z := assigned s (gather src 20)
  have data_ := assignedData (gather src 20) s
  have copied := gathered src s 20 apart
  let x := vals L k levels tests phase depth rot normal
  have get (i : Fin 20) : z.ints (wires i)=x i := (copied.1 i i.isLt).trans (bank i)
  obtain ⟨t,et,out,keep,dt⟩ := compileListExec xs tape (table.map (reindex wires)) 1700 (by decide)
    (fun j => z.ints j) z (fun _ =>rfl)
  have eq : (fun i : Fin 20 => z.ints (wires i))=x := funext get
  rw [listCost,evalReindex,eq] at et
  have v (i : Fin 15) : t.ints (1700+i.val)=(table.get i).eval x := by
    have b := out (⟨i.val,by simpa [table] using i.isLt⟩ : Fin (table.map (reindex wires)).length)
    simpa only [List.get_eq_getElem,List.getElem_map,evalReindex,eq] using b
  refine ⟨t,(assignmentsExec xs tape (gather src 20) s).seq et,?_,?_,data_.trans dt⟩
  · intro i
    apply (v i).trans
    fin_cases i <;> first | rfl | (simp [x,vals,table,geometry,Expr.eval,xr,ng,trainPoint,perturbation] <;> ring <;> simp)
  · intro i hi; apply Eq.trans _ (copied.2 _ (by omega))
    obtain h|h|h := hi
    · exact keep _ (by omega)
    · exact keep _ (by omega)
    · exact MachineUpperFrame.keep et (show MachineUpperFrame.privateBelow 1740 calculate by decide) h

theorem polynomial : ∃ K a : ℕ,∀ (Z : ℕ) (x : Fin 20→ℕ),1≤Z→(∀ i,x i≤Z)→charge x≤K*Z^a := by
  obtain ⟨K,a,h⟩ := polynomialBound (costList table)
  refine ⟨K+160,a,?_⟩
  intro Z x pos b
  have u := h Z x pos b
  have v := Nat.one_le_pow a Z pos
  unfold charge; rw [Nat.add_mul];omega

end SeparatedGMM.MachineTrainingRowsHeader
