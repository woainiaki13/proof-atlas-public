import SeparatedGMM.MachineAnnulusFloodTurns

/-! A uniform threshold-component reader for both branches of the initializer. -/
namespace SeparatedGMM.MachineAnnulusComponent
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusFloodRow MachineAnnulusFloodSweep MachineAnnulusFloodTurns

def clearMask := countdown 374 (.seq (.prim (.literal 375 0) rfl) (.prim (.inc 375) rfl))

theorem clearExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (cnt : s.ints 374=m) :
    ∃ t, Executes xs tape clearMask s t (40*m+8) ∧ (∀ i<m, t.reals (s.ints 375+i)=0) ∧
      (∀ j, j<s.ints 375 ∨ s.ints 375+m≤j → t.reals j=s.reals j) ∧
      (∀ j, j≠374 → j≠375 → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 374) cnt,by simp,fun _ _=>rfl,fun _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ m ih =>
    let a := setI s 374 m
    let b := setR a 375 0
    let c := setI b 375 (b.ints 375+1)
    have dec_ : Executes xs tape (.prim (.dec 374) rfl) s a 8 := by
      apply Executes.prim; simp [a,step,place,setI,cnt]
    have zero : Executes xs tape (.prim (.literal 375 0) rfl) a b 8 := by
      apply Executes.prim; simp [b,step,place,setR]
    have inc_ : Executes xs tape (.prim (.inc 375) rfl) b c 8 := .prim rfl
    have cp : c.ints 375=s.ints 375+1 := by simp [a,b,c,setR,setI,write]
    obtain ⟨t,run,all,mem,regs,io⟩ := ih c (by simp [c,b,a,setR,setI,write])
    have nz : ¬(Guard.zero 374).holds s := by change s.ints 374≠0; omega
    refine ⟨t,?_,?_,?_,?_,⟨io.samples,io.coins,io.inputPos,io.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq (zero.seq inc_)) run using 1; omega
    · intro i hi; cases i with
      | zero => rw [Nat.add_zero,mem _ (Or.inl (by omega))]; simp [c,b,a,setR,setI,write]
      | succ i => simpa +arith [cp] using all i (by omega)
    · intro j hj
      rw [mem _ (by omega)]
      change write s.reals (s.ints 375) 0 j=_
      simp [write,show j≠s.ints 375 by omega]
    · intro j ne ne'; simpa [c,b,a,setR,setI,write,ne,ne'] using regs j ne ne'

def prepare : List Assignment := [.copy 375 367,.copy 374 356]
def init := Stmt.seq (assignments prepare) (.seq clearMask
  (.seq (.prim (.literal 369 1) rfl) (.prim (.icopy 374 356) rfl)))
def command := Stmt.seq init repeated
def budget (m : ℕ) := (turnBudget m+24)*m+40*m+48

theorem initExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (D : Fin m → Fin m → ℝ) (r : ℝ) (root : Fin m) (h : Raw s A D r) (seed : s.ints 369=A.old+root) :
    ∃ t, Executes xs tape init s t (40*m+40) ∧ Raw t A D r ∧ Holds t A {root} ∧
      MachineAnnulusFloodTurns.Frame s t A ∧ t.ints 374=m := by
  let a := assigned s prepare
  obtain ⟨b,run,zero,mem,keep,io⟩ := clearExec xs tape m a h.count
  have base : a.ints 375=A.old := h.old
  have ptr (j : ℕ) (ne : j≠374) (ne' : j≠375) : b.ints j=s.ints j := by
    simpa [a,prepare,assigned,Assignment.act,setI,write,ne,ne'] using keep j ne ne'
  let c := setR b 369 1
  let t := setI c 374 (c.ints 356)
  have mark : Executes xs tape (.prim (.literal 369 1) rfl) b c 8 := by
    apply Executes.prim; simp [c,setR,place,step]
  have reload : Executes xs tape (.prim (.icopy 374 356) rfl) c t 8 := .prim rfl
  have ti (j : ℕ) (ne : j≠374) (ne' : j≠375) : t.ints j=s.ints j := by
    simp [t,c,setR,setI,write,ne,ptr j ne ne']
  have outside (j : ℕ) (hj : j<A.old ∨ A.old+m≤j) : t.reals j=s.reals j := by
    change write b.reals (b.ints 369) 1 j=_
    rw [ptr 369 (by decide) (by decide),seed]
    have rr := root.isLt
    simp [write,show j≠A.old+root by omega,mem j (by rwa [base])]; rfl
  have om := A.oldMatrix
  have raw : Raw t A D r := ⟨(ti _ (by decide) (by decide)).trans h.count,
    (ti _ (by decide) (by decide)).trans h.matrix,(ti _ (by decide) (by decide)).trans h.old,
    (ti _ (by decide) (by decide)).trans h.dest,(ti _ (by decide) (by decide)).trans h.radius,
    (outside A.rad (Or.inl A.oldRad)).trans h.r,
    fun i j=>(outside _ (Or.inl (by have := offset_lt i j; omega))).trans (h.values i j)⟩
  refine ⟨t,?_,raw,?_,⟨⟨io.samples,io.coins,io.inputPos,io.output⟩,fun j hj=>ti _ (by omega) (by omega),
    fun j hj=>outside j hj.2.1⟩,?_⟩
  · convert (assignmentsExec xs tape prepare s).seq (run.seq (mark.seq reload)) using 1
    change _=16+(40*m+8+(8+8)); omega
  · intro i
    change write b.reals (b.ints 369) 1 (A.old+i)=_
    rw [ptr 369 (by decide) (by decide),seed]
    have z : b.reals (A.old+i)=0 := by simpa [base] using zero i i.isLt
    by_cases eq : i=root
    · simp [write,mask,eq]
    · have diff : i.val≠root.val := fun e=>eq (Fin.ext e)
      simp [write,mask,eq,diff,z]
  · simp [t,c,setI,setR,write,ptr _ (by decide : 356≠374) (by decide),h.count]

/-- An arbitrary diagonal is permitted: each expansion also retains its input mask. -/
def Encodes {m} (G : SimpleGraph (Fin m)) (D : Fin m → Fin m → ℝ) (r : ℝ) :=
  ∀ i j, i≠j → (D i j ≤ r ↔ G.Adj i j)

theorem layerComponent {m} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (D : Fin m → Fin m → ℝ)
    (r : ℝ) (root : Fin m) (enc : Encodes G D r) :
    ∀ l, layers D r {root} l = PhaseRecovery.flood G root l := by
  intro l; induction l with
  | zero => rfl
  | succ l ih =>
    rw [layers,ih]
    ext i
    simp only [grow,PhaseRecovery.flood,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (h|⟨j,hj,near⟩)
      · exact Or.inl h
      · by_cases eq : i=j
        · exact Or.inl (eq ▸ hj)
        · exact Or.inr ⟨j,hj,(enc i j eq).mp near⟩
    · rintro (h|⟨j,hj,edge⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,(enc i j edge.ne).mpr edge⟩

/-- Concrete machine execution and cubic credit, including singleton initialization,
all iterations and pointer swaps. The active output mask starts at register 367's address. -/
theorem componentRawExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (D : Fin m → Fin m → ℝ)
    (r : ℝ) (root : Fin m) (enc : Encodes G D r) (h : Raw s A D r) (seed : s.ints 369=A.old+root) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (PhaseRecovery.component G root) i) ∧
      MachineAnnulusFloodTurns.Frame s t A ∧ Raw t (orientation A m) D r := by
  obtain ⟨a,init_,raw,holds,fr,ct⟩ := initExec xs tape s A D r root h seed
  obtain ⟨t,c,ex,cap,rt,ht,ft⟩ := repeatedExec xs tape a A D r {root} raw holds ct
  refine ⟨t,40*m+40+c,init_.seq ex,by unfold budget; omega,?_,⟨fr.toIO.trans ft.toIO,
    fun j hj=>(ft.stable j hj).trans (fr.stable j hj),fun j hj=>(ft.memory j hj).trans (fr.memory j hj)⟩,rt⟩
  intro i
  rw [rt.old,ht,layerComponent G D r root enc]
  simp [PhaseRecovery.component]

theorem componentExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (D : Fin m → Fin m → ℝ)
    (r : ℝ) (root : Fin m) (enc : Encodes G D r) (h : Raw s A D r) (seed : s.ints 369=A.old+root) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (PhaseRecovery.component G root) i) ∧
      MachineAnnulusFloodTurns.Frame s t A := by
  obtain ⟨t,c,ex,cap,vals,fr,_⟩ := componentRawExec xs tape s A G D r root enc h seed
  exact ⟨t,c,ex,cap,vals,fr⟩

theorem nodeExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses m)
    (X : Fin m → E) (r : ℝ) (root : Fin m) (h : Raw s A (fun i j=>dist (X i) (X j)) r)
    (seed : s.ints 369=A.old+root) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (LowInitializer.node X r root) i) ∧
      MachineAnnulusFloodTurns.Frame s t A := by
  apply componentExec xs tape s A (LowInitializer.graph X r) _ r root _ h seed
  intro i j ne; change _ ↔ i≠j ∧ _; simp [ne]

end SeparatedGMM.MachineAnnulusComponent
