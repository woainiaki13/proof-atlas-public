import SeparatedGMM.MachineJacobiRotation
import SeparatedGMM.MachineNatural

/-! In-place complex column- or row-pair update for a Jacobi rotation. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiMix
open Machine (State Tape)
open MachineCompiler MachineEMLoops MachineEMArith

def takePair : List Scalar := [.cp 1 30,.cp 2 31,.cp 3 32,.cp 4 33]
def phasePair : List Scalar := [.mul 11 9 3,.mul 12 10 4,.sub 11 11 12,.mul 12 9 4,.mul 13 10 3,.plus 12 12 13]
/-- z = phase × y. The outputs are c x + s z and -s x + c z. -/
def realPair : List Scalar := [.mul 13 7 1,.mul 14 8 11,.plus 15 13 14,
  .mul 13 7 11,.mul 14 8 1,.sub 17 13 14]
def imagPair : List Scalar := [.mul 13 7 2,.mul 14 8 12,.plus 16 13 14,
  .mul 13 7 12,.mul 14 8 2,.sub 18 13 14]
def savePair : List Scalar := [.cp 30 15,.cp 31 16,.cp 32 17,.cp 33 18]

def asComplex (s : State) (a b : ℕ) : ℂ := ⟨readR s a,readR s b⟩

structure Pointers (s : State) (X Y : ℕ) : Prop where
  base : Fixed s
  xr : s.ints (ptr 30)=X
  xi : s.ints (ptr 31)=X+1
  yr : s.ints (ptr 32)=Y
  yi : s.ints (ptr 33)=Y+1
  xlow : 22<X
  ylow : 22<Y
  disjoint : X+1<Y ∨ Y+1<X

private theorem carry {s t : State} (e : t.ints=s.ints) {X Y} (p : Pointers s X Y) : Pointers t X Y :=
  ⟨fun j hj => (congrFun e _).trans (p.base j hj),(congrFun e _).trans p.xr,
    (congrFun e _).trans p.xi,(congrFun e _).trans p.yr,(congrFun e _).trans p.yi,p.xlow,p.ylow,p.disjoint⟩

def left (c s : ℝ) (p x y : ℂ) := (c:ℂ)*x+(s:ℂ)*(p*y)
def right (c s : ℝ) (p x y : ℂ) := (c:ℂ)*(p*y)-(s:ℂ)*x

private theorem takeSpec (s : State) {X Y} (p : Pointers s X Y) :
    let t := run s takePair
    asComplex t 1 2=asComplex s 30 31 ∧ asComplex t 3 4=asComplex s 32 33 ∧
    ∀ j,7≤j → j≤10 → readR t j=readR s j := by
  intro t; have f := p.base; have xl := p.xlow;have yl := p.ylow
  have x1 (j : ℕ) (lo : j≤4) : X≠j := by omega
  have x2 (j : ℕ) (lo : j≤4) : X+1≠j := by omega
  have y1 (j : ℕ) (lo : j≤4) : Y≠j := by omega
  have y2 (j : ℕ) (lo : j≤4) : Y+1≠j := by omega
  simp (disch := decide) [t,asComplex,takePair,run,Scalar.run,f 1 (by decide),f 2 (by decide),
    f 3 (by decide),f 4 (by decide),p.xr,p.xi,p.yr,p.yi,x1,x2,y1,y2]
  intro j hj hk; simp [f j (by omega),show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,show j≠4 by omega]

private theorem phaseSpec (s : State) (f : Fixed s) :
    let t := run s phasePair
    asComplex t 11 12=asComplex s 9 10*asComplex s 3 4 ∧ ∀ j≤10, readR t j=readR s j := by
  intro t
  refine ⟨?_,?_⟩
  · apply Complex.ext <;> simp [t,asComplex,phasePair,run,Scalar.run,Complex.mul_re,Complex.mul_im,
      f 9 (by decide),f 10 (by decide),f 3 (by decide),f 4 (by decide),f 11 (by decide),f 12 (by decide),f 13 (by decide)]
  · intro j hj; simp [t,phasePair,run,Scalar.run,f j (by omega),f 11 (by decide),f 12 (by decide),
      f 13 (by decide),show j≠11 by omega,show j≠12 by omega,show j≠13 by omega]

private theorem pairSpec (s : State) (f : Fixed s) :
    let t := run (run s realPair) imagPair
    asComplex t 15 16=(readR s 7:ℂ)*asComplex s 1 2+(readR s 8:ℂ)*asComplex s 11 12 ∧
    asComplex t 17 18=(readR s 7:ℂ)*asComplex s 11 12-(readR s 8:ℂ)*asComplex s 1 2 := by
  intro t
  constructor <;> apply Complex.ext <;>
    simp [t,asComplex,realPair,imagPair,run,Scalar.run,Complex.mul_re,Complex.mul_im,
      f 1 (by decide),f 2 (by decide),f 7 (by decide),f 8 (by decide),f 11 (by decide),
      f 12 (by decide),f 13 (by decide),f 14 (by decide),f 15 (by decide),f 16 (by decide),
      f 17 (by decide),f 18 (by decide)]

private theorem saveSpec (s : State) {X Y} (p : Pointers s X Y) :
    let t := run s savePair
    asComplex t 30 31=asComplex s 15 16 ∧ asComplex t 32 33=asComplex s 17 18 ∧
    ∀ j, j≠X → j≠X+1 → j≠Y → j≠Y+1 → t.reals j=s.reals j := by
  intro t; have f := p.base; have sep := p.disjoint;have xl:=p.xlow;have yl:=p.ylow
  have ne (j : ℕ) (h : j≤22) : j≠X ∧ j≠X+1 ∧ j≠Y ∧ j≠Y+1 := by omega
  constructor
  · simp [t,asComplex,savePair,run,Scalar.run,p.xr,p.xi,p.yr,p.yi,f 16 (by decide),
      (ne 16 (by decide)).1,show X≠Y by omega,show X≠Y+1 by omega,show X+1≠Y by omega,
      show X+1≠Y+1 by omega]
  constructor
  · simp [t,asComplex,savePair,run,Scalar.run,p.xr,p.xi,p.yr,p.yi,f 17 (by decide),f 18 (by decide),
      ne 17 (by decide),ne 18 (by decide)]
  · intro j h1 h2 h3 h4
    simp [t,savePair,run,Scalar.run,storeR,MachineSigns.setR,Machine.write,p.xr,p.xi,p.yr,p.yi,h1,h2,h3,h4]

def code := Stmt.seq ((command takePair).compile 0) (.seq ((command phasePair).compile 0)
  (.seq ((command realPair).compile 0) (.seq ((command imagPair).compile 0) ((command savePair).compile 0))))

private def dst : Scalar → ℕ
  | .lit v _ | .cp v _ | .plus v _ _ | .sub v _ _ | .mul v _ _ | .div v _ _ | .sqrt v _ => v

private theorem stable (s : State) (ops : List Scalar) (j : ℕ)
    (h : ∀ a∈ops,s.ints (ptr (dst a))≠j) : (run s ops).reals j=s.reals j := by
  induction ops generalizing s with
  | nil => rfl
  | cons a tail ih =>
    have ne := h a (.head _)
    have same : (a.run s).ints=s.ints := by cases a <;> rfl
    rw [run,ih _ (fun b hb => same ▸ h b (.tail _ hb))]
    cases a <;> simp [dst] at ne <;> simp [Scalar.run,storeR,MachineSigns.setR,Machine.write,Ne.symm ne]

private def localOps := takePair ++ phasePair ++ realPair ++ imagPair

private theorem run_append (s : State) (a b : List Scalar) : run s (a++b)=run (run s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (a.run s)

structure Frame (s t : State) (X Y : ℕ) : Prop where
  ints : t.ints=s.ints
  cells : ∀ j, (j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ 22<j) → j≠X → j≠X+1 → j≠Y → j≠Y+1 → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev
  inputPos : t.inputPos=s.inputPos

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) {X Y : ℕ} (p : Pointers s X Y) :
    ∃ t c, Executes xs tape code s t c ∧ c≤832 ∧ Frame s t X Y ∧
      asComplex t 30 31=left (readR s 7) (readR s 8) (asComplex s 9 10) (asComplex s 30 31) (asComplex s 32 33) ∧
      asComplex t 32 33=right (readR s 7) (readR s 8) (asComplex s 9 10) (asComplex s 30 31) (asComplex s 32 33) := by
  let a := run s takePair
  let b := run a phasePair
  let u := run (run b realPair) imagPair
  let t := run u savePair
  have ai : a.ints=s.ints := sameInts ..
  have bi : b.ints=a.ints := sameInts ..
  have us : u=run s localOps := by simp [u,b,a,localOps,run_append]
  have ti : t.ints=u.ints := sameInts ..
  have ui : u.ints=s.ints := us ▸ sameInts ..
  have af := (carry ai p).base
  have bf := (carry (bi.trans ai) p).base
  have up := carry ui p
  obtain ⟨ax,ay,ac⟩ := takeSpec s p
  obtain ⟨by_,bc⟩ := phaseSpec a af
  obtain ⟨ux,uy⟩ := pairSpec b bf
  obtain ⟨tx,ty,tr⟩ := saveSpec u up
  have step (ops : List Scalar) (v : State) (ok : Valid v ops) := runExec xs tape ops v 0 ok
  obtain ⟨c1,e1,h1⟩ := step takePair s (by trivial)
  obtain ⟨c2,e2,h2⟩ := step phasePair a (by trivial)
  obtain ⟨c3,e3,h3⟩ := step realPair b (by trivial)
  obtain ⟨c4,e4,h4⟩ := step imagPair (run b realPair) (by trivial)
  obtain ⟨c5,e5,h5⟩ := step savePair u (by trivial)
  have cost : c1+(c2+(c3+(c4+c5)))≤832 := by
    change c1≤128 at h1;change c2≤192 at h2;change c3≤192 at h3;change c4≤192 at h4;change c5≤128 at h5;omega
  have safe (j : ℕ) (ok : j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ 22<j) : u.reals j=s.reals j := by
    rw [us];apply stable;intro k hk
    have bounds : ∀ a∈localOps, dst a≤4 ∨ 11≤dst a ∧ dst a≤18 := by decide
    have bnd := bounds k hk
    rw [p.base _ (by omega)];omega
  have sr (v : State) (l : List Scalar) : (run v l).coins=v.coins ∧ (run v l).outputRev=v.outputRev ∧
      (run v l).inputPos=v.inputPos := by
    induction l generalizing v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a l ih => cases a <;> exact ih _
  have i1 := sr s localOps
  have i2 := sr u savePair
  have fields : Frame s t X Y :=
    ⟨ti.trans ui,fun j hj hX hX' hY hY' => (tr j hX hX' hY hY').trans (safe j hj),
      (noSamples u savePair).trans (us ▸ noSamples s localOps),i2.1.trans (us ▸ i1.1),
      i2.2.1.trans (us ▸ i1.2.1),i2.2.2.trans (us ▸ i1.2.2)⟩
  have cs (j : ℕ) (lo : 7≤j) (hi : j≤10) : readR b j=readR s j := (bc j hi).trans (ac j lo hi)
  have xeq : asComplex b 1 2=asComplex s 30 31 := by
    rw [← ax]; unfold asComplex;rw [bc 1 (by decide),bc 2 (by decide)]
  have peq : asComplex a 9 10=asComplex s 9 10 := by
    unfold asComplex;rw [ac 9 (by decide) (by decide),ac 10 (by decide) (by decide)]
  refine ⟨t,_,e1.seq (e2.seq (e3.seq (e4.seq e5))),cost,fields,?_,?_⟩
  · rw [tx,ux,cs 7 (by decide) (by decide),cs 8 (by decide) (by decide),xeq,by_,peq,ay];rfl
  · rw [ty,uy,cs 7 (by decide) (by decide),cs 8 (by decide) (by decide),xeq,by_,peq,ay];rfl

end SeparatedGMM.MachineJacobiMix
