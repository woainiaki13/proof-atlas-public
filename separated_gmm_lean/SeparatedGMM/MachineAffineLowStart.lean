import SeparatedGMM.MachineAffineLowLayout

/-! Install the low-branch threshold factor, scanner ports, and later numerical
readout ports while retaining the fitted plane and all projected observations. -/
namespace SeparatedGMM.MachineAffineLowStart
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineAffineSchedule MachineAffineFresh MachineAffineSpatial MachineAffineTranspose MachineAffineLowLayout

private def pointers : List Assignment := [.const 12 11,.const 13 8]
def factor := Stmt.seq (MachineCast.cast 2 11) (.seq (assignments pointers)
  (.seq (.prim (.literal 13 3) rfl) (.prim (.mul 12 13 12) rfl)))

theorem factorExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape factor s t (32*s.ints 2+80) ∧ t.reals 11=3*(s.ints 2:ℝ) ∧
      (∀ j,30≤j → t.reals j=s.reals j) ∧ (∀ j,j<12 ∨ 52≤j → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨a,ha,v,_,ai,mem,sc,bc,out⟩ := MachineCast.castExec xs tape s 2 11 (by decide)
  let b := assigned a pointers
  let c := setR b 13 3
  let t := setR c 12 (realReg c 13*realReg c 12)
  have ew : Executes xs tape (.prim (.literal 13 3) rfl) b c 8 := .prim rfl
  have em : Executes xs tape (.prim (.mul 12 13 12) rfl) c t 8 := .prim rfl
  have run : Executes xs tape factor s t (32*s.ints 2+80) := by
    convert ha.seq ((assignmentsExec xs tape pointers a).seq (ew.seq em)) using 1
  refine ⟨t,run,?_,?_,?_,⟨sc,bc,out,MachineAffineFrame.inputPos run (by decide)⟩⟩
  · change write (write a.reals 8 3) 11 (_*_) 11=_
    simpa [t,c,b,pointers,assigned,Assignment.act,setR,setI,write,realReg] using congrArg (fun z : ℝ=>3*z) v
  · intro j hj; simp [t,c,b,pointers,assigned,Assignment.act,setR,setI,write,show j≠11 by omega,show j≠8 by omega,mem j (by omega) (by omega)]
  · intro j hj
    have old : a.ints j=s.ints j := hj.elim (fun h=>ai _ (by omega)) (MachineUpperFrame.keep ha (bound:=52) (by decide))
    simp [t,c,b,pointers,assigned,Assignment.act,setR,setI,write,show j≠12 by omega,show j≠13 by omega,old]

def ports : List Assignment := [
  .copy 401 212,.copy 402 213,.copy 403 214,.copy 405 210,.copy 406 211,.copy 407 205,.copy 408 204,.const 383 11,
  .copy 430 212,.copy 431 213,.copy 432 214,.copy 433 216,.copy 434 205,.copy 437 1,.copy 438 215,
  .copy 450 1,.copy 451 205,.copy 452 206,.copy 453 0,.copy 454 203,.copy 455 215,.copy 456 200,.copy 457 201,
  .copy 458 217,.copy 459 218,.copy 460 219]

def code := Stmt.seq factor (.seq plan (assignments ports))
def cost (x : Fin 5 → ℕ) (m p mat : ℕ) := 32*x 2+80+(24+(costList MachineAffineLowLayout.table).eval (args x m p mat)+8*ports.length)

structure Masks (s : State) (mat k p m : ℕ) : Prop where
  masks : s.ints 430=(buffers mat k p m).masks
  cards : s.ints 431=(buffers mat k p m).cards
  flags : s.ints 432=(buffers mat k p m).flags
  count : s.ints 433=MachineAnnulusTable.count m
  size : s.ints 434=m
  rows : s.ints 437=k
  out : s.ints 438=(buffers mat k p m).output

structure Ready {p m d} (s : State) (k N w : ℕ) (pk : p≤k) (mp : 0<m) (Y : Fin m → Point p) : Prop where
  input : MachineAnnulusTable.Inputs (scanLayout (metric d k N m p) k p m (metricLo ..)) (fun i=>AffineSampling.vec (Y i)) w s
  masks : s.ints 401=(numbers d k N m p).masks
  cards : s.ints 402=(numbers d k N m p).cards
  flags : s.ints 403=(numbers d k N m p).flags
  select : Masks s (metric d k N m p) k p m
  readout : MachineAffineReadout.Registers (numericalLayout d k N m p pk mp) s
  addresses : Book s (numbers d k N m p)
  planePorts : Stored s d k N m p

private theorem euclidean {p} (x y : Point p) : Parameters.dist₂ x y=dist (AffineSampling.vec x) (AffineSampling.vec y) := by
  rw [AffineFit.dist_eq,dist_eq_norm_sub]; rfl

theorem run {d n p m} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ) (N : ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (pk : p≤x 1) (mp : 0<m)
    (f : Stored s d (x 1) N m p) (Y : Fin m → Point p)
    (distances : ∀ i j : Fin m,s.reals (metric d (x 1) N m p+i.val*m+j)=Parameters.dist₂ (Y i) (Y j)) :
    ∃ t, Executes xs tape code s t (cost x m p (metric d (x 1) N m p)) ∧ Ready (d:=d) t (x 1) N (x 2) pk mp Y ∧
      (∀ j,32≤j → t.reals j=s.reals j) ∧ (∀ j : Fin 5,t.ints j=x j) ∧ Streams s t := by
  obtain ⟨a,ha,threshold,mem,keep,st⟩ := factorExec xs tape s
  have inputs (j : Fin 5) := (keep j (Or.inl (by omega))).trans (regs j)
  have touch (j : ℕ) (hj : 52≤j) := keep j (Or.inr hj)
  have af : Stored a d (x 1) N m p :=
    ⟨(touch _ (by decide)).trans f.origin,(touch _ (by decide)).trans f.basis_,(touch _ (by decide)).trans f.raw,
    (touch _ (by decide)).trans f.projected,(touch _ (by decide)).trans f.distances,(touch _ (by decide)).trans f.count,
    (touch _ (by decide)).trans f.rank⟩
  obtain ⟨b,hb,bk,g,bi,bm,bs⟩ := planExec xs tape a x inputs af
  let t := assigned b ports
  have ht := assignmentsExec xs tape ports b
  have proto : Executes xs tape code s t (cost x m p (metric d (x 1) N m p)) := by
    have s2 : s.ints 2=x 2 := regs 2
    rw [s2] at ha
    exact ha.seq (hb.seq ht)
  have values (j : ℕ) (hj : 32≤j) : t.reals j=s.reals j := (congrFun bm j).trans (mem j (by omega))
  have valid (i j : Fin m) : t.reals (metric d (x 1) N m p+i.val*m+j.val)=dist (AffineSampling.vec (Y i)) (AffineSampling.vec (Y j)) :=
    (values _ (by have := metricLo d (x 1) N m p; omega)).trans ((distances i j).trans (euclidean ..))
  have mult : t.reals 11=3*(x 2:ℝ) := (congrFun bm 11).trans (by simpa only [show s.ints 2=x 2 from regs 2] using threshold)
  have a0 : b.ints 0=d := (bi 0).trans rd
  have lower (j : ℕ) (hj : j<340) := MachineFrame.intsKeep ht (lo:=340) (by decide) hj
  have addr : Book t (numbers d (x 1) N m p) := by
    cases bk; constructor <;> (rw [lower _ (by decide)]; assumption)
  have planePorts : Stored t d (x 1) N m p := by
    cases g; constructor <;> (rw [lower _ (by decide)]; assumption)
  refine ⟨t,proto,⟨⟨g.count,g.distances,bk.old,bk.dest,rfl,valid,mult⟩,bk.masks,bk.cards,bk.flags,
    ⟨bk.masks,bk.cards,bk.flags,bk.count,g.count,bi 1,bk.output⟩,
    ⟨bi 1,g.count,g.rank,a0,g.projected,bk.output,g.origin,g.basis_,bk.tr,bk.means,bk.result⟩,addr,planePorts⟩,
    values,fun j=>(MachineFrame.intsKeep ht (lo:=340) (by decide) (by omega : j.val<340)).trans (bi j),
    bs.samples.trans st.samples,bs.coins.trans st.coins,bs.output.trans st.output,bs.inputPos.trans st.inputPos⟩
end SeparatedGMM.MachineAffineLowStart
