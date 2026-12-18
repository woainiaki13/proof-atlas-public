import SeparatedGMM.MachineOuterSizes
import SeparatedGMM.InitializerResources

/-! Commit the exact affine/coarse observation count and the *joint* normal
request to generator argument registers 5 and 6. The fresh §8 batch follows
the raw prefix and is consumed by its own verified program. -/
noncomputable section
namespace SeparatedGMM.MachineOuterCounts
open Machine MachineCompiler MachineInput MachineNatural MachineSchedule MachinePublicTape MachineOuterSizes

def ports : Fin 10 → Fin 1045 := ![1030,1032,1034,1036,1037,1038,1039,1041,1042,1043]
def counts (high : Bool) : List (Expr 10) :=
  let n : Expr 10 := .var 0
  let T : Expr 10 := .var 1
  let M : Expr 10 := .var 2
  let low : Expr 10 := .var 3
  let sketch : Expr 10 := .var 4
  let qr : Expr 10 := .var 5
  let pilot : Expr 10 := .var 6
  let N : Expr 10 := .var 7
  let r : Expr 10 := .var 8
  let L : Expr 10 := .plus (.var 9) (.nat 1)
  if high then
    [.plus M (.plus pilot (.times L (.plus (.times n (.times N (.nat 2))) T))),
     .plus sketch (.plus qr (.times L (.times n (.times N (.plus r r)))))]
  else [.plus M low,sketch]

def commit (high : Bool) := Stmt.seq (compileList 1045 ((counts high).map (reindex ports)))
  (.seq (MachinePublicNat.copyI 5 1045) (MachinePublicNat.copyI 6 1046))

def values (t : State) := fun i : Fin 10 => t.ints (ports i)

theorem commitExec {d n : ℕ} (xs : List Bool) (tape : Tape d n) (s : State) (high : Bool) :
    ∃ t c, Executes xs tape (commit high) s t c ∧
      c=(costList ((counts high).map (reindex ports))).eval (fun i => s.ints i)+16 ∧
      t.ints 5=((counts high)[0]'(by cases high <;> decide)).eval (values s) ∧
      t.ints 6=((counts high)[1]'(by cases high <;> decide)).eval (values s) ∧
      (∀ j<1045,j≠5→j≠6→t.ints j=s.ints j) ∧ SameData s t := by
  obtain ⟨u,eu,get,keep,data_⟩ := compileListExec xs tape ((counts high).map (reindex ports)) 1045 (by decide)
    (fun i => s.ints i) s (fun _=>rfl)
  let v := setI u 5 (u.ints 1045)
  let t := setI v 6 (v.ints 1046)
  have ev : Executes xs tape (MachinePublicNat.copyI 5 1045) u v 8 := .prim rfl
  have et : Executes xs tape (MachinePublicNat.copyI 6 1046) v t 8 := .prim rfl
  have ix (i : Fin 2) : i.val<(counts high).length := by cases high <;> exact i.isLt
  have val (i : Fin 2) : u.ints (1045+i.val)=((counts high)[i.val]'(ix i)).eval (values s) := by
    have h := get ⟨i.val,by simpa only [List.length_map] using ix i⟩
    simpa only [List.get_eq_getElem,List.getElem_map,evalReindex,values] using h
  refine ⟨t,_,eu.seq (ev.seq et),by omega,?_,?_,?_,data_⟩
  · simpa [v,t,setI,write] using val 0
  · simpa [v,t,setI,write] using val 1
  · intro j h h5 h6; simp [t,v,setI,write,h5,h6,keep j h]

def highs (k d s R p z last : ℕ) : Fin 10 → ℕ :=
  ![PhaseBudget.depth z,PhaseBudget.panel s p z,AffineSampling.sampleSize k d s R,LowInitializer.sampleCount k p s,d*p,p*p,
    6800*k,PhaseBudget.batch z,p/4,last]

theorem highExact {k d s R p : ℕ} (hk : 3≤k) (ks : k≤s) (hr : 1≤R) (pred : ProjectedCoarse.high p s R) :
    let A := ProjectedCoarse.design hk ks hr pred
    let L := HighPhysical.layout k p A.r A.n A.N A.T A.L
    let v := highs k d s R p (ProjectedCoarse.z s R) (A.L-1)
    (((counts true)[0]'(by decide)).eval v,((counts true)[1]'(by decide)).eval v) =
      (AffineSampling.sampleSize k d s R+L.raw,d*p+L.scalars) := by
  intro A L v
  have c := MachinePhysicalOffsets.highCounts k p A.r A.L A.n A.N A.T
  have pos : 0<A.L := Nat.succ_pos _
  have r : A.r=p/4 := rfl
  have N : A.N=PhaseBudget.batch (ProjectedCoarse.z s R) := rfl
  have n : A.n=PhaseBudget.depth (ProjectedCoarse.z s R) := rfl
  have T : A.T=PhaseBudget.panel s p (ProjectedCoarse.z s R) := rfl
  change _=(_,d*p+(HighPhysical.layout ..).scalars)
  rw [c.1,c.2]
  simp [v,counts,Expr.eval,highs,MachinePhysicalOffsets.highRaw,MachinePhysicalOffsets.highNormals,r,N,n,T,
    Nat.sub_add_cancel (show 1≤A.L from pos)]

theorem lowExact (k d s R p : ℕ) :
    let v := highs k d s R p (ProjectedCoarse.z s R) 0
    (((counts false)[0]'(by decide)).eval v,((counts false)[1]'(by decide)).eval v) =
      (AffineSampling.sampleSize k d s R+LowInitializer.sampleCount k p s,d*p) := by rfl

end SeparatedGMM.MachineOuterCounts
