import SeparatedGMM.MachineTensorScore
import SeparatedGMM.MachineLoop
import SeparatedGMM.TensorScoreScale

/-! Score a fresh signal at every model in a contiguous scale grid. The score
loop carries the Boolean conjunction across the whole grid and charges each
integer-word advance as an actual unary counter loop. -/
noncomputable section
namespace SeparatedGMM.MachineScoreGrid
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorNetwork
  MachineTensorScore TensorProgram TensorPacked

def accept := Stmt.branch (.le 39 28) (.prim (.iconst 37 0) rfl) .skip
def advance := Stmt.seq (inc 39) (MachineNatural.add 43 29 47)
def body := Stmt.seq MachineTensorScore.code (.seq accept advance)
def code := countdown 38 body

def stride (K r p : ℕ) := 2*((p*K)*r*K)
def stepCost (K r p : ℕ) := work K r p+40+32*stride K r p
abbrev good {K r} (D : List (Coeff r K K)) (w : Fin r → ℂ) (threshold : ℝ) :=
  (∑ i, ‖evaluate D w i‖^2)<threshold

structure Saved (s t : Machine.State) (P : ℕ) : Prop where
  regs : ∀ j, j<50 → j≠37 → j≠38 → j≠39 → j≠43 → j≠47 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → j<P → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem single {d n K r p} (xs : List Bool) (tape : Tape d n) (s : Machine.State)
    (D : List (Coeff r K K)) (len : D.length=p) (w : Fin r → ℂ) (threshold : ℝ) (W C P O T : ℕ)
    (pub : Inputs s K r p W C P O) (hk : 0<K) (strideReg : s.ints 29=stride K r p)
    (zeroReg : s.ints 28=0) (thresholdReg : s.ints 39=T) (valT : s.reals T=threshold)
    (loT : 30≤T) (safeT : T<P) (loC : 30≤C) (loW : 30≤W) (safeC : C+stride K r p≤P)
    (safeW : W+2*r≤P) (safeP : P+2*K≤O) (mat : Matrices s C D) (vec : Vector s W w) :
    ∃ t, Executes xs tape body s t (stepCost K r p) ∧
      t.ints 37=(if good D w threshold then s.ints 37 else 0) ∧ t.ints 38=s.ints 38 ∧
      t.ints 39=T+1 ∧ t.ints 43=C+stride K r p ∧ Saved s t P := by
  classical
  obtain ⟨u,hu,val,ui,ur,us,uc,uo⟩ := packedExec xs tape D W C P O s w (by simpa [len] using pub) hk loC loW
    (by simpa [len,stride] using safeC) safeW safeP mat vec
  rw [len] at hu
  have res : (Guard.le 39 28).holds u ↔ ¬good D w threshold := by
    change u.reals (u.ints 39)≤u.reals (u.ints 28) ↔ _
    rw [ui _ (by decide),ui _ (by decide),thresholdReg,zeroReg,ur _ loT safeT,valT,val]
    exact not_lt.symm
  have check : ∃ a, Executes xs tape accept u a 16 ∧ a.ints 37=(if good D w threshold then u.ints 37 else 0) ∧
      (∀ j, j≠37 → a.ints j=u.ints j) ∧ MachineNatural.SameData u a := by
    by_cases h : good D w threshold
    · exact ⟨u,.no (fun z=>res.mp z h) (.skip _),by simp [h],fun _ _=>rfl,.refl _⟩
    · exact ⟨setI u 37 0,.yes (res.mpr h) (.prim rfl),by simp [h,setI,write],
        fun j hj=>by simp [setI,write,hj],rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,ha,flag,ai,ad⟩ := check
  let b := setI a 39 (a.ints 39+1)
  have hb : Executes xs tape (inc 39) a b 8 := .prim rfl
  obtain ⟨t,ht,ptr,ti,td⟩ := MachineNatural.addExec xs tape 43 29 47 b (by decide)
  have bi (j : ℕ) (hi : j<50) (n37 : j≠37) (n39 : j≠39) : b.ints j=s.ints j := by
    simp [b,setI,write,n39,ai j n37,ui j hi]
  have strideB := (bi 29 (by decide) (by decide) (by decide)).trans strideReg
  rw [strideB] at ht ptr
  refine ⟨t,?_,?_,?_,?_,?_,⟨?_,fun j lo hi=>(congrFun td.1 j).trans ((congrFun ad.1 j).trans (ur j lo hi)),
    td.2.2.1.trans (ad.2.2.1.trans us),td.2.2.2.1.trans (ad.2.2.2.1.trans uc),
    td.2.2.2.2.trans (ad.2.2.2.2.trans uo)⟩⟩
  · convert hu.seq (ha.seq (hb.seq ht)) using 1; unfold stepCost; omega
  · simp [ti 37 (by decide) (by decide),b,setI,write,flag,ui 37 (by decide)]
  · exact (ti 38 (by decide) (by decide)).trans (bi 38 (by decide) (by decide) (by decide))
  · simp [ti 39 (by decide) (by decide),b,setI,write,ai 39 (by decide),ui 39 (by decide),thresholdReg]
  · rw [ptr,bi 43 (by decide) (by decide) (by decide),pub.coeff]
  · intro j hj h37 _ h39 h43 h47
    exact (ti j h47 h43).trans (bi j hj h37 h39)

theorem matTransport {r K} {a t : Machine.State} {C P : ℕ} {D : List (Coeff r K K)}
    (f : ∀ j, 30≤j → j<P → t.reals j=a.reals j) (lo : 30≤C) (bound : C+stride K r D.length≤P)
    (mat : Matrices a C D) : Matrices t C D := by
  intro u b i j
  let bb : Fin (D.length*K) := ⟨u*K+b,MachineTapeLayout.indexBound u b⟩
  let ii : Fin (D.length*K*r) := ⟨(bb:ℕ)*r+i,MachineTapeLayout.indexBound bb i⟩
  have lim := MachineTapeLayout.indexBound ii j
  change coeffOffset K r u b i j<D.length*K*r*K at lim
  unfold stride at bound
  unfold MachineTensorRow.cell MachineTensorRow.atCell
  rw [f _ (by omega) (by omega), f _ (by omega) (by omega)]
  exact mat u b i j

theorem vecTransport {r} {a t : Machine.State} {W P : ℕ} {w : Fin r → ℂ}
    (f : ∀ j, 30≤j → j<P → t.reals j=a.reals j) (lo : 30≤W) (bound : W+2*r≤P) (vec : Vector a W w) :
    Vector t W w := by
  intro i
  unfold MachineTensorRow.cell MachineTensorRow.atCell
  rw [f _ (by omega) (by omega), f _ (by omega) (by omega)]
  exact vec i

theorem scanExec {d n K r p q} (xs : List Bool) (tape : Tape d n) (s : Machine.State)
    (D : Fin q → List (Coeff r K K)) (len : ∀ i,(D i).length=p) (w : Fin r → ℂ) (threshold : Fin q → ℝ)
    (W C P O T : ℕ) (pub : Inputs s K r p W C P O) (hk : 0<K) (strideReg : s.ints 29=stride K r p)
    (zeroReg : s.ints 28=0) (thresholdReg : s.ints 39=T) (cnt : s.ints 38=q)
    (valT : ∀ i : Fin q,s.reals (T+i)=threshold i) (loT : 30≤T) (safeT : T+q≤P)
    (loC : 30≤C) (loW : 30≤W) (safeC : C+q*stride K r p≤P) (safeW : W+2*r≤P) (safeP : P+2*K≤O)
    (mat : ∀ i : Fin q, Matrices s (C+i*stride K r p) (D i)) (vec : Vector s W w) :
    ∃ t, Executes xs tape code s t ((stepCost K r p+24)*q+8) ∧
      t.ints 37=(if ∀ i, good (D i) w (threshold i) then s.ints 37 else 0) ∧ Saved s t P := by
  classical
  let pass (i : ℕ) := ∀ a : Fin q, (a:ℕ) < i → good (D a) w (threshold a)
  let inv (i : ℕ) (a : Machine.State) := Saved s a P ∧
    a.ints 43=C+i*stride K r p ∧ a.ints 39=T+i ∧ a.ints 37=(if pass i then s.ints 37 else 0)
  have fst : inv 0 s := by
    refine ⟨⟨fun _ _ _ _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩,by simpa using pub.coeff,by simpa using thresholdReg,?_⟩
    simp [pass]
  have one (i : ℕ) (hiq : i<q) (a : Machine.State) (ia : inv i a) (_cnt : a.ints 38=q-i) :
      ∃ t, Executes xs tape body (setI a 38 (q-(i+1))) t (stepCost K r p) ∧ inv (i+1) t ∧ t.ints 38=q-(i+1) := by
    obtain ⟨fa,aC,aT,aF⟩ := ia
    let j : Fin q := ⟨i,hiq⟩
    let b := setI a 38 (q-(i+1))
    have bi (x : ℕ) (h : x≠38) : b.ints x=a.ints x := by simp [b,setI,write,h]
    have bs (x : ℕ) (hx : x<50) (h37 : x≠37) (h38 : x≠38) (h39 : x≠39) (h43 : x≠43) (h47 : x≠47) :=
      (bi x h38).trans (fa.regs x hx h37 h38 h39 h43 h47)
    have pubB : Inputs b K r p W (C+i*stride K r p) P O := by
      refine ⟨?_,?_,?_,(bi 43 (by decide)).trans aC,?_,?_,?_⟩ <;>
        rw [bs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exacts [pub.width,pub.dim,pub.signal,pub.seed,pub.next,pub.depth]
    have bound : C+i*stride K r p+stride K r p≤P := by
      have h := Nat.mul_le_mul_right (stride K r p) (show i+1≤q by omega)
      rw [Nat.add_mul,one_mul] at h; omega
    have f (x : ℕ) (lx : 30≤x) (ux : x<P) : b.reals x=s.reals x := fa.reals x lx ux
    obtain ⟨t,run,flag,tc,tt,cc,ft⟩ := single xs tape b (D j) (len j) w (threshold j) W (C+i*stride K r p) P O (T+i)
      pubB hk ((bs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans strideReg)
      ((bs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zeroReg)
      ((bi _ (by decide)).trans aT) ((f _ (by omega) (by omega)).trans (valT j)) (by omega) (by omega)
      (by omega) loW bound safeW safeP (matTransport f (by omega) (by simpa [len] using bound) (mat j))
      (vecTransport f loW safeW vec)
    have more : pass (i+1) ↔ pass i ∧ good (D j) w (threshold j) := by
      constructor
      · intro ph; exact ⟨fun x hx=>ph x (by omega),ph j (by change i < i+1; omega)⟩
      · rintro ⟨prev,next⟩ x hx
        by_cases eq : (x:ℕ)=i
        · have xj : x=j := Fin.ext eq; exact xj ▸ next
        · exact prev x (by omega)
    refine ⟨t,run,⟨⟨fun x hx h37 h38 h39 h43 h47=>(ft.regs x hx h37 h38 h39 h43 h47).trans (bs x hx h37 h38 h39 h43 h47),
      fun x lx ux=>(ft.reals x lx ux).trans (f x lx ux),ft.samples.trans fa.samples,ft.coins.trans fa.coins,
      ft.output.trans fa.output⟩,by rw [cc,Nat.add_mul,one_mul]; omega,by omega,?_⟩,?_⟩
    · rw [flag,bi _ (by decide),aF]
      by_cases old : pass i <;> by_cases now : good (D j) w (threshold j) <;> simp [more,old,now]
    · simpa [b,setI,write] using tc
  obtain ⟨t,run,⟨ft,_,_,flag⟩,_⟩ := MachineLoop.invariant xs tape body 38 q (stepCost K r p) inv one 0
    (Nat.zero_le _) s fst (by simpa using cnt)
  have complete : pass q ↔ ∀ i, good (D i) w (threshold i) := ⟨fun g i=>g i i.isLt,fun g i _=>g i⟩
  exact ⟨t,by simpa [code] using run,by simpa [complete] using flag,ft⟩

end SeparatedGMM.MachineScoreGrid
