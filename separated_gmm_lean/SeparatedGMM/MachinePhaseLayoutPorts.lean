import SeparatedGMM.MachinePhaseLayout
import SeparatedGMM.MachinePublicNat

/-! Materialize the graph, mask and scale-training ports from the outer schedule,
saved-count cursor and immutable Haar-bank pointers. -/
namespace SeparatedGMM.MachinePhaseLayout.Ports
open Machine MachineCompiler MachineInput MachineNatural MachinePublicTape MachineSchedule MachineGaussianBatch

abbrev E := Expr 17
local instance (n : ℕ) : OfNat E n := ⟨.nat n⟩
local instance : Add E := ⟨.plus⟩
local instance : Mul E := ⟨.times⟩

def input : Fin 17 → Fin 1247 := ![1,1024,1042,1204,1030,1041,1032,1044,1043,1230,1231,1066,1068,1069,1246,1244,1241]
def arguments {α : Type} (v : Fin 17 → α) : Sizes α :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16⟩
def values (a : Sizes ℕ) : Fin 17 → ℕ :=
  ![a.k,a.p,a.r,a.m,a.levels,a.N,a.T,a.J,a.last,a.M,a.sweeps,a.phase,a.H,a.past,a.rot,a.raw,a.normal]
def Inputs (a : Sizes ℕ) (s : State) := ∀ i : Fin 17,s.ints (input i)=values a i

def wiring {α : Type} [Add α] [Mul α] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 4] [OfNat α 5] [OfNat α 6800]
    (a : Sizes α) : List (ℕ × α) :=
  let b := layout a
  [(379,b.adj),(1200,a.p),(1201,a.T),(1202,b.panel),
   (1203,a.r),(1204,a.m),(1205,a.H),(1206,b.centers),
   (1207,b.radii),(1208,b.scalar+2),(1209,b.scalar+3),(1210,b.K),
   (1211,a.levels),(1212,b.signal),(1213,b.coeff),(1214,b.work),
   (1215,b.next),(1216,b.cutoffs),(1217,a.J+1),(1218,b.stride),
   (1600,a.r),(1602,b.K),(1603,a.M),(1605,a.N),
   (1606,b.tags),(1607,b.plus),(1608,b.minus),(1610,b.seed),
   (1611,b.output),(1612,b.x),(1613,b.y),(1614,b.matrix),
   (1615,b.vectors),(1616,b.packed),(1617,b.clip),(1618,b.reciprocal),
   (1619,b.g1),(1620,b.g2),(1621,b.g),(1622,b.theta),
   (1623,a.sweeps),(1625,b.slab),(1700,a.p),(1701,a.r),
   (1702,a.m),(1703,a.H),(1704,a.N),(1707,b.scalar+4),
   (1709,b.centers),(1710,b.radii),(1711,b.scalar+2),(1712,b.tags),
   (1713,b.plus),(1714,b.minus),(1800,b.rx),(1801,b.rg),
   (1860,b.scalar),(1861,b.scalar+1),(1862,b.scalar+4),(1863,b.unpacked),
   (2102,b.transpose),(2103,b.unrotated),(2104,b.tail),(2105,b.end_)]

def expressions := (wiring (arguments (Expr.var : Fin 17 → E))).map Prod.snd
def names := (wiring (arguments (Expr.var : Fin 17 → E))).map Prod.fst
def moves (base : ℕ) : List ℕ → List Assignment
  | [] => []
  | dst::rest => .copy dst base :: moves (base+1) rest

private theorem moveSpec (s : State) (base : ℕ) (d : List ℕ) (distinct : d.Nodup) (small : ∀ i∈d,i<base) :
    let z := assigned s (moves base d)
    (∀ i : Fin d.length,z.ints (d.get i)=s.ints (base+i)) ∧ (∀ j,j∉d → z.ints j=s.ints j) := by
  induction d generalizing s base with
  | nil => exact ⟨fun i => Fin.elim0 i,fun _ _ => rfl⟩
  | cons dst rest ih =>
    have no := List.nodup_cons.mp distinct
    have di := small dst (by simp)
    let a := setI s dst (s.ints base)
    have v := ih a (base+1) no.2 (fun j h => (small j (List.mem_cons_of_mem dst h)).trans (by omega))
    refine ⟨fun i => ?_,fun j h => ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) i
      · exact (v.2 dst no.1).trans (by simp [a,setI,write])
      · have eq := v.1 l
        change (assigned a (moves (base+1) rest)).ints (rest.get l)=s.ints (base+(l.val+1))
        rw [eq]; simp only [a,setI,write,if_neg (show base+1+l.val≠dst by omega)]
        congr 1 <;> omega
    · exact (v.2 _ (fun h' => h (List.mem_cons_of_mem _ h'))).trans (by simp [a,setI,write,show j≠dst by rintro rfl; exact h (by simp)])

def code := Stmt.seq (compileList 2200 (expressions.map (reindex input))) (assignments (moves 2200 names))
def cost : E := .plus (costList expressions) (.nat (8*names.length))

private theorem countMoves (l : List ℕ) (base : ℕ) : (moves base l).length=l.length := by
  induction l generalizing base <;> simp [moves, *]

private theorem calcCost {a b} (f : Fin a→Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  have single (e : Expr a) : (reindex f e).cost=reindex f e.cost := by induction e <;> simp_all [reindex,Expr.cost]
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,single,ih]

def Bound (a : Sizes ℕ) (t : State) := ∀ q∈wiring a,t.ints q.1=q.2

private theorem decode (a : Sizes ℕ) :
    wiring a=List.zip names (expressions.map (Expr.eval (values a))) := by rfl

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (a : Sizes ℕ) (s : State) (h : Inputs a s) :
    ∃ t,Executes xs tape code s t (cost.eval (values a)) ∧ Bound a t ∧
      (∀ i<2200,i∉names → t.ints i=s.ints i) ∧ SameData s t := by
  obtain ⟨u,run,vals,low,data_⟩ := compileListExec xs tape (expressions.map (reindex input)) 2200
    (by decide) (fun i => s.ints i) s (fun _ => rfl)
  have eq : (fun i => s.ints (input i))=values a := funext h
  rw [calcCost,evalReindex,eq] at run
  let t := assigned u (moves 2200 names)
  have mv := assignmentsExec xs tape (moves 2200 names) u
  rw [countMoves] at mv
  obtain ⟨atPort,away⟩ := moveSpec u 2200 names (by decide) (by decide)
  refine ⟨t,run.seq mv,?_,fun j hj ne => (away _ ne).trans (low j hj),data_.trans (assignedData _ _)⟩
  intro q hq
  rw [decode] at hq
  obtain ⟨i,hi,word⟩ := List.getElem_of_mem hq
  have hn : i<names.length := by simpa only [List.length_zip,List.length_map,show expressions.length=names.length from rfl,min_self] using hi
  have he : i<expressions.length := hn
  let j : Fin names.length := ⟨i,hn⟩
  have vi := vals (⟨i,by simpa using he⟩ : Fin (expressions.map (reindex input)).length)
  have name : q.1=names[i]'j.isLt := by
    rw [←word]; simp [List.getElem_zip]
  have value : q.2=(expressions[i]'he).eval (values a) := by
    rw [←word]; simp [List.getElem_zip]
  rw [name,value]
  exact (atPort j).trans (by simpa [j,List.get_eq_getElem,evalReindex,eq] using vi)

end SeparatedGMM.MachinePhaseLayout.Ports
