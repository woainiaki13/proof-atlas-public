import SeparatedGMM.MachineBandPreparation
import SeparatedGMM.MachineObservedPhases

/-! The phase loop protects the physical prefix and the durable scalar values.
Only the current band, three loop counters, and the history are mutable. -/
noncomputable section
namespace SeparatedGMM.MachineBandEnvironment
open Machine MachineCompiler MachineInput MachineSigns MachineBasin MachineObservedPhases
open MachineBandPreparation MachineGaussianBatch

def addresses (b : ℕ) : Addresses := ⟨b+16,b,b+1⟩

abbrev held (i : ℕ) := i<7 ∨ (1024 ≤ i ∧ i ≤ 1044) ∨ i=1064 ∨ i=1065 ∨
  (1069 ≤ i ∧ i ≤ 1087) ∨ i=1219 ∨ i=1222 ∨ i=1230 ∨ i=1231 ∨ (1240 ≤ i ∧ i ≤ 1246)

structure Memory (b : ℕ) (reference s : State) : Prop where
  ints : ∀ i, held i → s.ints i=reference.ints i
  cells : ∀ i, 30 ≤ i → i<b+12 → i≠b → s.reals i=reference.reals i

theorem Memory.refl (b : ℕ) (s : State) : Memory b s s := ⟨fun _ _=>rfl,fun _ _ _ _=>rfl⟩
theorem Memory.trans {b : ℕ} {s t u : State} (a : Memory b s t) (c : Memory b t u) : Memory b s u :=
  ⟨fun _ h=>(c.ints _ h).trans (a.ints _ h),fun _ l h v=>(c.cells _ l h v).trans (a.cells _ l h v)⟩

theorem closed (b : ℕ) (r : State) : Env (addresses b) (Memory b r) := by
  constructor
  · intro s j v h ctr
    refine ⟨?_,h.cells⟩
    intro i hi
    rw [show (setI s j v).ints i=s.ints i by simp [setI,write,show i≠j by unfold held at hi;omega]]
    exact h.ints _ hi
  · intro s v h fixed
    refine ⟨h.ints,?_⟩
    intro i low high ne
    have reg : s.ints 1070=b := fixed.2.1
    rw [show (setR s 1070 v).reals i=s.reals i by simp [setR,write,reg,ne]]
    exact h.cells _ low high ne

theorem bundle {p k R z b raw} {r s : State} {hk : 0<k} {X : GlobalBands.Raw k p}
    (h : Header (R:=R) r b raw z hk X) (f : Memory b r s) (lo : 30≤b) :
    MachineHighScalarLayout.layout s b raw ∧ s.ints 1069=b+16 ∧
      MachineHighScalars.Values s b p (PhaseBudget.depth z)
        (MachineTrainingConstants.schedule p k z).clip (MachineTrainingConstants.schedule p k z).threshold := by
  refine ⟨fun i hi => (f.ints _ (by unfold held;omega)).trans (h.layout _ hi),
    (f.ints _ (by decide)).trans h.record,?_⟩
  have eq (i : ℕ) (n : 0 < i) (k : i<12) := f.cells (b+i) (by omega) (by omega) (by omega)
  obtain ⟨q1,q2,q4,q5,q6,q7,q8,q9,q10,q11⟩ := h.constants
  constructor <;> rw [eq _ (by decide) (by decide)] <;> assumption

def reloadRoutes : List Assignment := [.const 946 20,.const 947 21]
def reload := Stmt.seq (assignments reloadRoutes) (.seq (.prim (.copy 946 1074) rfl) (.prim (.copy 947 1075) rfl))

/-- Scratch real registers may be overwritten between phases. Restore both
numerical cutoffs from the protected header before running the physical spill. -/
theorem restore {D l p k S R z b raw M} (xs : List Bool) (tape : Tape D l) (s base : State)
    (hk : 0<k) (X : GlobalBands.Raw k p) (lo : 30≤b) (hdr : Header (R:=R) base b raw z hk X)
    (pub : Public base p k S R z M) (mem : Memory b base s) :
    ∃ t, Executes xs tape reload s t 32 ∧ MachineTrainingConstants.Data t p k S z ∧
      (∀ i, i≠946 → i≠947 → t.ints i=s.ints i) ∧
      (∀ j, j≠20 → j≠21 → t.reals j=s.reals j) ∧ Stable s t := by
  let a := assigned s reloadRoutes
  let t0 := setR a 946 (realReg a 1074)
  let t := setR t0 947 (realReg t0 1075)
  have ex : Executes xs tape reload s t 32 := (assignmentsExec xs tape reloadRoutes s).seq
    ((show Executes xs tape (.prim (.copy 946 1074) rfl) a t0 8 from .prim rfl).seq
    (show Executes xs tape (.prim (.copy 947 1075) rfl) t0 t 8 from .prim rfl))
  obtain ⟨slot,_,stored⟩ := bundle hdr mem lo
  have pc : s.ints 1074=b+4 := slot 4 (by decide)
  have pt : s.ints 1075=b+5 := slot 5 (by decide)
  have ir (i : ℕ) (v : i≠946) (w : i≠947) : t.ints i=s.ints i := by
    simp [t,t0,a,reloadRoutes,assigned,Assignment.act,setR,setI,write,v,w]
  have rg (i : ℕ) (h : held i) := (ir i (by unfold held at h;omega) (by unfold held at h;omega)).trans (mem.ints _ h)
  refine ⟨t,ex,⟨(rg _ (by decide)).trans pub.rows,(rg _ (by decide)).trans pub.panel,(rg _ (by decide)).trans pub.levels,
    (rg _ (by decide)).trans pub.radius,(rg _ (by decide)).trans hdr.gridExponent,(rg _ (by decide)).trans hdr.degree,
    (rg _ (by decide)).trans hdr.width,(rg _ (by decide)).trans hdr.sweeps,?_,?_⟩,ir,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · simpa [t,t0,a,reloadRoutes,assigned,Assignment.act,setR,setI,realReg,write,pc] using stored.clipped
  · simpa [t,t0,a,reloadRoutes,assigned,Assignment.act,setR,setI,realReg,write,pt,show b+5≠20 by omega] using stored.cutoff
  · intro i v w; simp [t,t0,a,reloadRoutes,assigned,Assignment.act,setR,setI,realReg,write,v,w]

end SeparatedGMM.MachineBandEnvironment
