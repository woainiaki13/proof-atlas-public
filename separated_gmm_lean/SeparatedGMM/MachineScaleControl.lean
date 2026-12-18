import SeparatedGMM.MachineRankOps
import SeparatedGMM.MachineTrainingStageABI
import SeparatedGMM.MachineTrainingRowsSaved
import SeparatedGMM.MachineTrainingRowsPhysical

/-! A scale reuses the same row and Jacobi workspaces for all learned layers.
Only the source positions, the active width, and the coefficient cursor advance. -/
noncomputable section
namespace SeparatedGMM.MachineScaleControl
open Machine MachineOutput MachineCompiler MachineRankOps MachineTrainingRowsPorts MachineTrainingStage
open RecursiveTraining TensorPacked

def past {n r N} (v : Fin n → Batch r N) (j : ℕ) (i : Fin j) : Batch r N :=
  if h : i.val<n then v ⟨i.val,h⟩ else fun _ => none

theorem pastFull {n r N} (v : Fin n → Batch r N) : past v n=v := by
  funext i
  exact dif_pos i.isLt

theorem trainedNext {n r N} (c : Schedule) (v : Fin n → Batch r N) (i : Fin n) :
    trained c (past v (i.val+1))=trained c (past v i.val)++
      [RecursiveLayerData.nextMatrix c (run c i.val (past v i.val)) (v i)] := by
  rw [RecursiveLayerData.split]
  simp only [past,Fin.coe_castSucc,Fin.val_last,dif_pos i.isLt]
  rfl

theorem activeNext {n r N} (c : Schedule) (v : Fin n → Batch r N) (i : Fin n) :
    run c (i.val+1) (past v (i.val+1))=step c (run c i.val (past v i.val)) (v i) :=
  prefixNext c v i

/-- The two input strides are computed from the shape of the current batch. -/
def init : List Op := [.cp 1705 1800,.cp 1706 1801,.cp 1708 2006,.cp 1609 2005,.cp 1624 2005,
  .lit 1601 1,.lit 1604 0,.cp 1802 1700,.plus 1802 1700,.times 1802 1802 1704,
  .cp 1803 1701,.plus 1803 1701,.times 1803 1803 1704,.cp 1807 1030]

def advance : List Op := [.plus 1705 1802,.plus 1706 1803,.cp 1601 30,.inc 1604,.plus 1624 1625]

def body := Stmt.seq MachineTrainingRows.code (.seq MachineTrainingStage.code (MachineRankOps.code advance))
def code := Stmt.seq (MachineRankOps.code init) (countdown 1807 body)

def startCost (p r N : ℕ) :=
  160+32*p+32*r+(40+32*N)*(p+p)+(40+32*N)*(r+r)
def nextCost (p r N slab : ℕ) := 64+32*(N*(p+p))+32*(N*(r+r))+32*slab

theorem initBound (f : ℕ → ℕ) (p r N : ℕ) (hp : f 1700=p) (hr : f 1701=r) (hn : f 1704=N) :
    cost f init ≤ startCost p r N := by
  simp [MachineRankOps.cost,init,Op.assign,Op.dst,Op.cost,Op.val,write,hp,hr,hn,startCost]
  omega

theorem advanceBound (f : ℕ → ℕ) (p r N slab : ℕ)
    (a : f 1802=N*(p+p)) (b : f 1803=N*(r+r)) (d : f 1625=slab) :
    cost f advance ≤ nextCost p r N slab := by
  simp [MachineRankOps.cost,advance,Op.assign,Op.dst,Op.cost,Op.val,write,a,b,d,nextCost]
  omega

/-- Integer words surviving every training layer and scale initialization. -/
def Persistent (x : ℕ) := 1000 ≤ x ∧ (x<1698 ∨ 1700 ≤ x) ∧
  x≠1601 ∧ x≠1604 ∧ x≠1609 ∧ x≠1624 ∧ x≠1705 ∧ x≠1706 ∧ x≠1708 ∧
  x≠1715 ∧ x≠1716 ∧ (x<1740 ∨ 1765 ≤ x) ∧ x≠1802 ∧ x≠1803 ∧ x≠1807 ∧ (x<1900 ∨ 1950 ≤ x)

theorem outerPersistent {x : ℕ} (hi : 2000 ≤ x) : Persistent x := by unfold Persistent; omega

/-- Caller-owned row ports, apart from the three ports set by the outer scale code. -/
def rowStatic {p r m H N} (L : Arena p r m H N) (s : State) :=
  ∀ i : Fin 15, i.val ≠ 5 → i.val ≠ 6 → i.val ≠ 8 → s.ints (1700+i.val)=geometry L i

/-- The output table, height, depth, and current slab are initialized by this code. -/
def stageStatic (z : Layout) (r N M sweeps : ℕ) (s : State) :=
  ∀ i, 1600 ≤ i → i ≤ 1625 → i ≠ 1601 → i ≠ 1604 → i ≠ 1609 → i ≠ 1624 →
    s.ints i=env z r 1 0 N M sweeps i

structure Live {p r m H N} (L : Arena p r m H N) (z : Layout) (M sweeps h j rx rg : ℕ) (s : State) : Prop where
  row : rowStatic L s
  stage : stageStatic z r N M sweeps s
  rot : s.ints 1705=rx+j*(N*(p+p))
  noise : s.ints 1706=rg+j*(N*(r+r))
  inv : s.ints 1708=L.inv
  coeff : s.ints 1609=z.C
  width : s.ints 1601=h
  depth : s.ints 1604=j
  slab : s.ints 1624=cursor z j r (M+1)
  xstep : s.ints 1802=N*(p+p)
  gstep : s.ints 1803=N*(r+r)

theorem Live.ports {p r m H N M sweeps h j rx rg} {L : Arena p r m H N} {z : Layout} {s : State}
    (a : Live L z M sweeps h j rx rg s) : Ports s z r h j N M sweeps := by
  intro i lo hi
  by_cases h₁ : i=1601
  · subst i; exact a.width
  by_cases h₂ : i=1604
  · subst i; exact a.depth
  by_cases h₃ : i=1609
  · subst i; exact a.coeff
  by_cases h₄ : i=1624
  · subst i; exact a.slab
  have eq := a.stage i lo hi h₁ h₂ h₃ h₄
  interval_cases i <;> first | exact eq | contradiction

theorem Live.copy {p r m H N M sweeps h j rx rg} {L : Arena p r m H N} {z : Layout} {s t : State}
    (a : Live L z M sweeps h j rx rg s)
    (keep : ∀ i, 1600 ≤ i → i ≤ 1803 → (i<1698 ∨ 1700 ≤ i) → i ≠ 1715 → i ≠ 1716 → (i<1740 ∨ 1765 ≤ i) → t.ints i=s.ints i) :
    Live L z M sweeps h j rx rg t := by
  have e (i : ℕ) (lo : 1600 ≤ i) (hi : i ≤ 1714) (gap : i<1698 ∨ 1700 ≤ i) := keep i lo (by omega) gap (by omega) (by omega) (by omega)
  refine ⟨fun i h₁ h₂ h₃ => (e _ (by omega) (by omega) (by omega)).trans (a.row i h₁ h₂ h₃),
    fun i lo hi h₁ h₂ h₃ h₄ => (e i lo (by omega) (by omega)).trans (a.stage i lo hi h₁ h₂ h₃ h₄),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact (e _ (by decide) (by decide) (by decide)).trans (by first | exact a.rot | exact a.noise | exact a.inv | exact a.coeff | exact a.width | exact a.depth | exact a.slab)
                  | exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by first | exact a.xstep | exact a.gstep)

end SeparatedGMM.MachineScaleControl
