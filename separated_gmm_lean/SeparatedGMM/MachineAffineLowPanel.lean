import SeparatedGMM.MachineAffinePanel

/-! The low-dimensional panel schedule after the runtime affine-dimension guard. -/
namespace SeparatedGMM.MachineAffineLowPanel
open Machine MachineCompiler MachineSchedule MachineAffineThin MachineAffineFresh MachineAffinePanel
open MachineAffineSchedule MachineAffineGramDispatch MachineAffineBatch MachineAffineSpatial MachineTapeLayout MachineAffineHistory

def branch (q : Expr 5) := MachineAffinePanel.code q (lowCount q)
def charge (q : Expr 5) := MachineAffinePanel.cost q (lowCount q)
def panel := dispatch (branch (.var 0)) (branch (.var 1))
def panelFuel := Expr.plus (lowCharge (charge (.var 0))) (highCharge (charge (.var 1)))
def code (A : ℕ) := Stmt.seq (MachineAffineReference.code A) panel
def fuel (A : ℕ) (x : Fin 5 → ℕ) := MachineAffineReference.fuel A x+panelFuel.eval x

private theorem rowsEq {d n m i j} (tape : Tape d n) (ij : i=j) (p : i+m≤n) (q : j+m≤n) :
    rows tape i m p=rows tape j m q := by subst j; rfl

private theorem branchExec {d n p M} (xs : List Bool) (tape : Tape d n) (s : State) (q : Expr 5) (x : Fin 5 → ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (cap : s.samples+M≤n)
    (rank : q.eval x=p) (size : (lowCount q).eval x=M) (small : p≤x 1) (P : AffineFit.Plane d p)
    (ref : ReferenceOut (k:=x 1) s (batchCount.eval x) P) :
    ∃ t, Executes xs tape (branch q) s t ((charge q).eval x) ∧
      Panel t (x 1) (batchCount.eval x) P (rows tape s.samples M cap) ∧
      Stored t d (x 1) (batchCount.eval x) M p ∧ (∀ j : Fin 5,t.ints j=x j) ∧
      t.samples=s.samples+M ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  subst p; subst M
  exact MachineAffinePanel.run xs tape s q (lowCount q) x rd regs cap small P ref

theorem panelExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j)
    (cap : s.samples+LowInitializer.sampleCount (x 1) (min d (x 1)) (x 2)≤n)
    (P : AffineFit.Plane d (min d (x 1))) (ref : ReferenceOut (k:=x 1) s (batchCount.eval x) P) :
    let p := min d (x 1)
    let M := LowInitializer.sampleCount (x 1) p (x 2)
    ∃ t c, Executes xs tape panel s t c ∧ c≤panelFuel.eval x ∧
      Panel t (x 1) (batchCount.eval x) P (rows tape s.samples M cap) ∧
      Stored t d (x 1) (batchCount.eval x) M p ∧ (∀ j : Fin 5,t.ints j=x j) ∧
      t.samples=s.samples+M ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro p M
  obtain ⟨u,hu,g⟩ := MachineAffineGramDispatch.prepareExec xs tape s x regs
  have ru (j : Fin 5) := (g.ints j (by omega)).trans (regs j)
  have ol : 32≤means d (x 1) (batchCount.eval x) := by dsimp [means,transposed,base]; omega
  have bl : 32≤basis d (x 1) (batchCount.eval x) := by dsimp [basis,powered,work,source,cov]; omega
  have ur : ReferenceOut (k:=x 1) u (batchCount.eval x) P :=
    ⟨fun j=>(g.reals _ (by omega) (by omega) (by omega)).trans (ref.origin j),
      fun i j=>(g.reals _ (by omega) (by omega) (by omega)).trans (ref.basis_ i j)⟩
  have uc : u.samples+M≤n := by rw [g.streams.samples]; exact cap
  have re := rowsEq tape g.streams.samples uc cap
  have s0 : s.ints 0=d := (regs 0).trans rd
  have s1 : s.ints 1=x 1 := regs 1
  by_cases full : d≤x 1
  · have rq : (Expr.var 0 : Expr 5).eval x=p := rd.trans (Nat.min_eq_left full).symm
    obtain ⟨t,ex,h,book,rt,ts,tc,to_,tp⟩ := branchExec xs tape u (.var 0) x rd ru uc rq
      (by rw [lowCountEq,rq]) (Nat.min_le_right ..) P ur
    rw [re] at h
    refine ⟨t,_,dispatchLow hu g (by rwa [s0,s1]) ex,?_,h,book,rt,by rwa [g.streams.samples] at ts,
      tc.trans g.streams.coins,to_.trans g.streams.output,tp.trans g.streams.inputPos⟩
    exact Nat.le_add_right ((lowCharge (charge (.var 0))).eval x) _
  · have thin : x 1<d := by omega
    have rq : (Expr.var 1 : Expr 5).eval x=p := (Nat.min_eq_right thin.le).symm
    obtain ⟨t,ex,h,book,rt,ts,tc,to_,tp⟩ := branchExec xs tape u (.var 1) x rd ru uc rq
      (by rw [lowCountEq,rq]) (Nat.min_le_right ..) P ur
    rw [re] at h
    refine ⟨t,_,dispatchHigh hu g (by rwa [s0,s1]) ex,?_,h,book,rt,by rwa [g.streams.samples] at ts,
      tc.trans g.streams.coins,to_.trans g.streams.output,tp.trans g.streams.inputPos⟩
    exact Nat.le_add_left _ _

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ) (x : Fin 5 → ℕ)
    (hA : 0<A) (hk : 0<x 1) (hd : 0<d) (hs : 0<x 2) (hR : 0<x 3)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (sc : s.samples=0) (bc : s.coins=0)
    (cap₁ : AffineFit.seedSize A (x 1) d (x 3)+AffineSampling.sampleSize (x 1) d (x 2) (x 3)≤n)
    (cap₂ : MachineAffineReference.consumed A (x 1) d (x 2) (x 3)+LowInitializer.sampleCount (x 1) (min d (x 1)) (x 2)≤n) :
    let p := min d (x 1)
    let M := LowInitializer.sampleCount (x 1) p (x 2)
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let S := AffineFit.seedSize A (x 1) d (x 3)
    let P := AffineFit.reference A (x 1) d (x 2) (x 3) hk hd (reordered N S cap₁ (history tape))
    let start := MachineAffineReference.consumed A (x 1) d (x 2) (x 3)
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤fuel A x ∧
      Panel t (x 1) N P (rows tape start M cap₂) ∧ Stored t d (x 1) N M p ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.samples=start+M ∧ t.coins=start ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro p M N S P start
  obtain ⟨u,cu,hu,fu,ref,us,uc,regsU,uo,up⟩ := MachineAffineReference.run xs tape s A x hA hk hd hs hR rd regs sc bc cap₁
  have eq : batchCount.eval x=N := by simpa only [rd] using countEq x
  have ref' : ReferenceOut (k:=x 1) u (batchCount.eval x) P := by rw [eq]; exact ref
  have cap : u.samples+M≤n := by rw [us]; exact cap₂
  obtain ⟨t,ct,ht,ft,h,book,rt,ts,tc,to_,tp⟩ := panelExec xs tape u x rd regsU cap P ref'
  rw [rowsEq tape us cap cap₂,eq] at h
  rw [eq] at book
  exact ⟨t,_,hu.seq ht,Nat.add_le_add fu ft,h,book,rt,ts.trans (congrArg (·+M) us),tc.trans uc,to_.trans uo,tp.trans up⟩

theorem fuelPolynomial (A : ℕ) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → fuel A x≤B*T^a := by
  obtain ⟨B,a,l⟩ := MachineAffineReference.fuelPolynomial A
  obtain ⟨C,b,r⟩ := polynomialBound panelFuel
  refine ⟨B+C,max a b,?_⟩
  intro T x ht hx
  rw [Nat.add_mul]
  exact Nat.add_le_add ((l T x ht hx).trans (Nat.mul_le_mul_left B (pow_le_pow_right₀ ht (le_max_left ..))))
    ((r T x ht hx).trans (Nat.mul_le_mul_left C (pow_le_pow_right₀ ht (le_max_right ..))))
end SeparatedGMM.MachineAffineLowPanel
