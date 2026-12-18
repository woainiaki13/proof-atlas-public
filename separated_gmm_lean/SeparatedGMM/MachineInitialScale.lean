import SeparatedGMM.MachineInitialBand
import SeparatedGMM.MachineBasinCore
import SeparatedGMM.MachinePublicConversions
import SeparatedGMM.MachineAffineFrame

/-! Convert the observed pilot minimum to the actual start of the public
geometric grid, with a positive public denominator even on coincident data. -/
noncomputable section
namespace SeparatedGMM.MachineInitialScale
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineBasin MachinePairStats

def castRows : List (ℕ×ℕ) := [(35,2),(3,3)]
def pointers : List Assignment := [.const 40 2,.const 41 3,.const 42 4]
def realOps : List RealOp := [.root 40 40,.lit 42 4,.mul 42 42 41,.mul 42 42 40,.div 36 36 42]
def normalize := Stmt.seq (MachinePublicConversions.convertList castRows) (.seq (assignments pointers) (ops realOps))
def code := Stmt.seq MachineInitialBand.minimum normalize

theorem norm {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p R : ℕ)
    (hp : 0<p) (hr : 0<R) (dim : s.ints 35=p) (rr : s.ints 3=R) (slot : 30≤s.ints 36) :
    ∃ t, Executes xs tape normalize s t ((32*p+48+(32*R+48))+64) ∧
      realReg t 36=GlobalBands.start p R (realReg s 36) ∧
      (∀ i, i<40 ∨ 52 ≤ i → t.ints i=s.ints i) ∧
      (∀ j,30≤j → j≠s.ints 36 → t.reals j=s.reals j) ∧ Stable s t := by
  obtain ⟨a,ea,av,ai,ar,as_,ac,ao⟩ := MachinePublicConversions.calcExec xs tape castRows
    (by simp [castRows]) (by simp [castRows]) (by decide) s
  let b := assigned a pointers
  have eb := assignmentsExec xs tape pointers a
  have p2 : b.reals 2=(p:ℝ) := (av (35,2) (by decide)).trans (by rw [dim])
  have r3 : b.reals 3=(R:ℝ) := (av (3,3) (by decide)).trans (by rw [rr])
  have keep (j : ℕ) (h : j<40 ∨ 52 ≤ j) : b.ints j=s.ints j := by
    simp [b,pointers,assigned,Assignment.act,setI,write,show j≠40 by omega,show j≠41 by omega,show j≠42 by omega,ai j (by omega)]
  have b36 : b.ints 36=s.ints 36 := keep _ (by decide)
  have b40 : b.ints 40=2 := rfl
  have b41 : b.ints 41=3 := rfl
  have b42 : b.ints 42=4 := rfl
  have kr (j : ℕ) (h : 30≤j) : b.reals j=s.reals j := ar j (by omega) (by simp [castRows];omega)
  have ds : 4*(R:ℝ)*Real.sqrt p≠0 := by positivity
  have pu : (0:ℝ)≤p := Nat.cast_nonneg _
  have good : validOps b realOps := by
    simp [realOps,validOps,RealOp.ok,RealOp.eval,setR,realReg,write,b40,b41,b42,p2,r3,pu,ds]
  let t := evalOps b realOps
  have et := opsExec xs tape realOps b good
  obtain ⟨ti,st,tr⟩ := opsFrame realOps b
  have q2 : s.ints 36≠2 := by omega
  have q4 : s.ints 36≠4 := by omega
  have cv : realReg t 36=GlobalBands.start p R (realReg s 36) := by
    simp [t,realOps,evalOps,realReg,setR,write,RealOp.eval,GlobalBands.start,b40,b41,b42,b36,q2,q4,kr _ slot,p2,r3]
  have ct : MachinePublicConversions.cost s castRows=((32*p+48)+(32*R+48)) := by
    simp [MachinePublicConversions.cost,castRows,dim,rr]
  rw [ct] at ea
  refine ⟨t,ea.seq (eb.seq et),cv,fun i h=>(congrFun ti i).trans (keep i h),?_,st.samples.trans as_,st.coins.trans ac,
    st.output.trans ao,MachineAffineFrame.inputPos (ea.seq (eb.seq et)) (by decide)⟩
  intro j hj ne
  apply (tr _ ?_).trans (kr _ hj)
  intro a ha
  simp only [realOps,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [RealOp.dest,b40,b42,b36,ne] <;> omega

theorem execute {d n p k R} (xs : List Bool) (tape : Tape d n) (s : State) (hk : 0<k) (hp : 0<p) (hr : 0<R)
    (X : GlobalBands.Raw k p) (dim : s.ints 35=p) (rr : s.ints 3=R) (cnt : s.ints 37=3400*k)
    (left : 30≤s.ints 33) (right : 30≤s.ints 34) (slot : 30≤s.ints 36) (lEnd : s.ints 33+(3400*k)*p≤s.ints 36)
    (rEnd : s.ints 34+(3400*k)*p≤s.ints 36)
    (rx : ∀ i : Fin (3400*k),reads s (s.ints 33+i.val*p) ((ScalePilot.makePairs X i).1))
    (ry : ∀ i : Fin (3400*k),reads s (s.ints 34+i.val*p) ((ScalePilot.makePairs X i).2)) :
    ∃ t, Executes xs tape code s t (((MachinePairStats.cost MachineRealFold.sqDist p+8)+(8+(MachineInitialBand.per p*(3400*k)+8)))+
        ((32*p+48+(32*R+48))+64)) ∧
      t.reals (s.ints 36)=GlobalBands.first k p R hk X ∧
      (∀ j, 30≤j → j≠s.ints 36 → t.reals j=s.reals j) ∧ Stable s t := by
  obtain ⟨a,ea,w,ai,ar,as_,ac,ao⟩ := MachineInitialBand.minExec xs tape s hk X dim cnt left right slot lEnd rEnd rx ry
  have a36 := ai 36 (by decide)
  obtain ⟨t,et,eq,ti,tr,fr⟩ := norm xs tape a p R hp hr ((ai 35 (by decide)).trans dim) ((ai 3 (by decide)).trans rr)
    (by rwa [a36])
  rw [w] at eq
  have t36 := (ti 36 (by decide)).trans a36
  have e : t.reals (s.ints 36)=GlobalBands.first k p R hk X := by rw [←t36]; exact eq
  refine ⟨t,ea.seq et,e,fun j h ne=>(tr j h (a36 ▸ ne)).trans (ar j h ne),fr.samples.trans as_,fr.coins.trans ac,
    fr.output.trans ao,MachineAffineFrame.inputPos (ea.seq et) (by decide)⟩

end SeparatedGMM.MachineInitialScale
