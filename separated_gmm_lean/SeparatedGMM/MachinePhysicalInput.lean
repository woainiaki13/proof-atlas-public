import SeparatedGMM.MachineStreamOrder
import SeparatedGMM.MachineNormalGenerator
import SeparatedGMM.MachineAffineBatch

/-! The actual generator and row loader realize a complete physical layout.
Public integer inputs 0,1,3,5,6 hold d,k,R,raw,scalars. Scalar normals occupy
cells [30,30+scalars), followed by all the unlabelled points in row-major order. -/
noncomputable section
namespace SeparatedGMM.MachinePhysicalInput
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineTapeLayout MachineStreamOrder
open PhysicalLayout
variable {d k : ℕ} {Y : Type*} [MeasurableSpace Y]

def initRows := Stmt.seq (.prim (.icopy 281 6) rfl) (.seq (.prim (.iconst 800 30) rfl)
  (.seq (add 281 800 282) (.prim (.icopy 280 5) rfl)))
def load (A : ℕ) := Stmt.seq (MachineNormalGenerator.code A) (.seq initRows MachineAffineBatch.readRows)

theorem initRowsExec {d n : ℕ} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape initRows s t 1000 ∧ t.ints 281=30+s.ints 6 ∧ t.ints 280=s.ints 5 ∧
      (∀ j<7, t.ints j=s.ints j) ∧ SameData s t := by
  let u := setI s 281 (s.ints 6)
  let v := setI u 800 30
  have eu : Executes xs tape (.prim (.icopy 281 6) rfl) s u 8 := .prim rfl
  have ev : Executes xs tape (.prim (.iconst 800 30) rfl) u v 8 := .prim rfl
  obtain ⟨w,ew,ptr,ij,dat⟩ := addExec xs tape 281 800 282 v (by decide)
  have n30 : v.ints 800=30 := by simp [v,setI,write]
  let t := setI w 280 (w.ints 5)
  have et : Executes xs tape (.prim (.icopy 280 5) rfl) w t 8 := .prim rfl
  have val : w.ints 5=s.ints 5 := by rw [ij 5 (by decide) (by decide)]; simp [v,u,setI,write]
  refine ⟨t,?_,?_,?_,?_,dat⟩
  · rw [n30] at ew; exact eu.seq (ev.seq (ew.seq et))
  · simpa [t,setI,write,v,u,n30,Nat.add_comm] using ptr
  · simpa [t,setI,write] using val
  · intro j hj
    have j0 : j≠280 := by omega
    have j1 : j≠281 := by omega
    have j2 : j≠282 := by omega
    have j8 : j≠800 := by omega
    simp [t,setI,write,j0,ij j j2 j1,v,u,j1,j8]

def readBank (L : Layout d Y) (s : State) : Y :=
  L.decode (fun i j => s.reals (30+L.scalars+i.val*d+j.val), fun i => s.reals (30+i.val))

attribute [local irreducible] GaussianTape.output
theorem loadExec (L : Layout d Y) (xs : List Bool) (A R : ℕ)
    (hk : 0<k) (hd : 0<d) (hR : 0<R) (hA : 0<A)
    (tape : Tape d (L.raw+simSize A k d R L.scalars)) (s : State)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rR : s.ints 3=R) (rr : s.ints 5=L.raw) (rq : s.ints 6=L.scalars)
    (sc : s.samples=0) (bc : s.coins=0) :
    let q := L.scalars
    let O := TapeLayout.nObs k q (GaussianTape.rejectCount k q)
    let B := TapeLayout.nBits q (GaussianTape.rootCount A k R q)
    let ordered := reorder L.raw O B (history tape)
    ∃ t c, Executes xs tape (load A) s t c ∧
      c≤(MachineNormalGenerator.budget A).eval (fun i => s.ints i)+1000+((48+36*d)*L.raw+8) ∧
      readBank L t=physical L A k R hk hd ordered ∧ t.samples=O+L.raw ∧ t.coins=B ∧
      t.outputRev=s.outputRev ∧ (∀ j<7,t.ints j=s.ints j) := by
  intro q O B ordered
  have co : O≤L.raw+(O+B) := by omega
  have cb : B≤L.raw+(O+B) := by omega
  obtain ⟨u,c,ex,hc,normal,us,ub,uo,ui⟩ := MachineNormalGenerator.generatorExec xs tape s A k R q hk hd hR hA rd rk rR rq sc bc co cb
  obtain ⟨v,ev,vp,vc,vi,vd⟩ := initRowsExec xs tape u
  have vD := (vi 0 (by decide)).trans ((ui 0 (by decide)).trans rd)
  have vC : v.ints 280=L.raw := vc.trans ((ui 5 (by decide)).trans rr)
  have vs : v.samples=O := vd.2.2.1.trans us
  have base : v.ints 281=30+q := vp.trans (by rw [ui 6 (by decide),rq])
  have capRows : v.samples+L.raw≤L.raw+simSize A k d R L.scalars := by
    change v.samples+L.raw≤L.raw+(O+B); omega
  obtain ⟨t,et,vals,kept,_,_,ti,ts,tb,to_,_⟩ := MachineAffineBatch.readRowsExec xs tape L.raw v vD vC capRows
  refine ⟨t,_,ex.seq (ev.seq et),by omega,?_,by rw [ts,vs],tb.trans (vd.2.2.2.1.trans ub),
    to_.trans (vd.2.2.2.2.trans uo),fun j hj => (ti j (by omega) (by omega) (by omega)).trans ((vi j hj).trans (ui j hj))⟩
  unfold readBank physical
  apply congrArg L.decode
  apply Prod.ext
  · funext i j
    change t.reals (30+q+i.val*d+j.val)=(AffineFit.partition L.raw (O+B) (reorder L.raw O B (history tape))).1 i j
    have h := vals i j
    rw [base] at h
    rw [h,observed]
    change tape.observations ⟨v.samples+i,_⟩ j=tape.observations ⟨O+i,_⟩ j
    exact congrArg (fun l => tape.observations l j) (Fin.ext (show v.samples+i.val=O+i.val by rw [vs]))
  · funext i
    change t.reals (30+i.val)=TapeLayout.simulate k d R q A hk hd (AffineFit.partition L.raw (O+B) (reorder L.raw O B (history tape))).2 i
    rw [kept (30+i.val) (Or.inl (by rw [base]; exact Nat.add_lt_add_left i.isLt _)),vd.1,normal i]
    unfold TapeLayout.simulate
    rw [simLayout]

end SeparatedGMM.MachinePhysicalInput
