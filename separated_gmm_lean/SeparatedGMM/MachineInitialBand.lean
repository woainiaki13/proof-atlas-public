import SeparatedGMM.MachineTapeLayout
import SeparatedGMM.MachinePairStats
import SeparatedGMM.MachinePilot
import SeparatedGMM.GlobalBands
import SeparatedGMM.MachineUpperFrame

/-! The observed high-dimensional starting scale uses the finite minimum of
Euclidean distances between the two halves of the seed block. -/
noncomputable section
namespace SeparatedGMM.MachineInitialBand
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineGaussianBatch MachineSigns MachinePairStats

def measure := radius 33 34 35
def choose := Stmt.branch (.le 60 36) (.prim (.copy 36 60) rfl) .skip
def advance := Stmt.seq (add 33 35 39) (add 34 35 39)
def body := Stmt.seq measure (.seq choose advance)
def scan := countdown 37 body
def minimum := Stmt.seq measure (.seq (.prim (.copy 36 60) rfl) scan)
def per (p : ℕ) := MachinePairStats.cost MachineRealFold.sqDist p+8+16+2*(32*p+16)+24

theorem distance {p : ℕ} (x y : Point p) : TensorPhysicalArray.dist y x=ScalePilot.distance (x,y) := by
  simp [TensorPhysicalArray.dist,ScalePilot.distance,Screen.radius,Screen.sqDistance]

private theorem chooseExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape choose s t 16 ∧ t.ints=s.ints ∧ realReg t 36=min (realReg s 36) (realReg s 60) ∧
      (∀ i, i≠s.ints 36 → t.reals i=s.reals i) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  by_cases h : realReg s 60≤realReg s 36
  · let t := setR s 36 (realReg s 60)
    have ex : Executes xs tape (.prim (.copy 36 60) rfl) s t 8 := .prim rfl
    refine ⟨t,.yes (g:=.le 60 36) h ex,rfl,?_,?_,rfl,rfl,rfl⟩
    · rw [min_eq_right h]; simp [t,setR,realReg,write]
    · intro i ne; simp [t,setR,write,ne]
  · exact ⟨s,.no (g:=.le 60 36) h (.skip s),rfl,(min_eq_left (le_of_not_ge h)).symm,fun _ _=>rfl,rfl,rfl,rfl⟩

abbrev keep (i : ℕ) := i<50 ∧ i≠33 ∧ i≠34 ∧ i≠37 ∧ i≠39

theorem finite {d n p} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (x y : Fin m → Point p)
    (dim : s.ints 35=p) (cnt : s.ints 37=m) (left : 30≤s.ints 33) (right : 30≤s.ints 34)
    (slot : 30≤s.ints 36) (lEnd : s.ints 33+m*p≤s.ints 36) (rEnd : s.ints 34+m*p≤s.ints 36)
    (rx : ∀ i : Fin m,reads s (s.ints 33+i.val*p) (x i))
    (ry : ∀ i : Fin m,reads s (s.ints 34+i.val*p) (y i)) :
    ∃ t, Executes xs tape scan s t (per p*m+8) ∧
      realReg t 36=MachineMin.foldMin (realReg s 36) (List.ofFn (fun i => ScalePilot.distance (x i,y i))) ∧
      (∀ j,keep j → t.ints j=s.ints j) ∧ (∀ j, 30≤j → j≠s.ints 36 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 37) cnt,by simp [MachineMin.foldMin],fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 37 m
    have ea : Executes xs tape (.prim (.dec 37) rfl) s a 8 := by apply Executes.prim; simp [step,place,a,setI,cnt]
    have ai (j : ℕ) (ne : j≠37) : a.ints j=s.ints j := by simp [a,setI,write,ne]
    obtain ⟨b,eb,bval,b60,bi,br,bs,bc,bo⟩ := radiusExec xs tape 33 34 35 a (x 0) (y 0)
      (by decide) (by decide) (by decide) ((ai _ (by decide)).trans dim) (by simpa only [ai 33 (by decide)] using left)
      (by simpa only [ai 34 (by decide)] using right) (by simpa [a,setI,write] using rx 0) (by simpa [a,setI,write] using ry 0)
    have b36 : b.ints 36=s.ints 36 := (bi _ (by decide)).trans (ai _ (by decide))
    have v0 : realReg b 60=ScalePilot.distance (x 0,y 0) := by
      unfold realReg; rw [b60,bval,distance]
    have old : realReg b 36=realReg s 36 := by unfold realReg; rw [b36,br _ slot]; rfl
    obtain ⟨c,ec,ci,cv,cr,cs,cc,co⟩ := chooseExec xs tape b
    have c35 : c.ints 35=p := by rw [ci,bi 35 (by decide),ai 35 (by decide),dim]
    obtain ⟨u,eu,ul,ui,ud⟩ := addExec xs tape 33 35 39 c (by decide)
    have u35 : u.ints 35=p := (ui _ (by decide) (by decide)).trans c35
    obtain ⟨v,ev,vr,vi,vd⟩ := addExec xs tape 34 35 39 u (by decide)
    have vk (j : ℕ) (h : keep j) := (vi j (by unfold keep at h; omega) (by unfold keep at h;omega)).trans
      ((ui j (by unfold keep at h;omega) (by unfold keep at h;omega)).trans ((congrFun ci j).trans ((bi j h.1).trans (ai j h.2.2.2.1))))
    have v37 : v.ints 37=m := by rw [vi _ (by decide) (by decide),ui _ (by decide) (by decide),ci,bi _ (by decide)]; simp [a,setI,write]
    have v33 : v.ints 33=s.ints 33+p := by rw [vi _ (by decide) (by decide),ul,c35,ci,bi _ (by decide),ai _ (by decide)]
    have v34 : v.ints 34=s.ints 34+p := by rw [vr,u35,ui _ (by decide) (by decide),ci,bi _ (by decide),ai _ (by decide)]
    have v36 := vk 36 (by decide)
    have cells (j : ℕ) (hj : 30≤j) (ne : j≠s.ints 36) : v.reals j=s.reals j := by
      rw [vd.1,ud.1,cr j (b36 ▸ ne),br j hj]; rfl
    have later (idx : Fin m) (j : Fin p) : (idx.val+1)*p+j.val < (m+1)*p := by
      have lim := MachineTapeLayout.indexBound idx.succ j; exact lim
    have lx (i : Fin m) : reads v (v.ints 33+i.val*p) (x i.succ) := by
      intro j; rw [show v.ints 33+i.val*p=s.ints 33+i.succ.val*p by rw [v33,Fin.val_succ,Nat.succ_mul];omega]
      rw [cells _ (by omega) (by have := later i j; change (↑i+1)*p+↑j<_ at this; change s.ints 33+((↑i+1)*p)+↑j≠_; omega)]
      exact rx i.succ j
    have ly (i : Fin m) : reads v (v.ints 34+i.val*p) (y i.succ) := by
      intro j; rw [show v.ints 34+i.val*p=s.ints 34+i.succ.val*p by rw [v34,Fin.val_succ,Nat.succ_mul];omega]
      rw [cells _ (by omega) (by have := later i j; change (↑i+1)*p+↑j<_ at this; change s.ints 34+((↑i+1)*p)+↑j≠_; omega)]
      exact ry i.succ j
    have vv : realReg v 36=min (realReg s 36) (ScalePilot.distance (x 0,y 0)) := by
      change v.reals (v.ints 36)=_; rw [vd.1,ud.1,v36,←b36,←ci]; exact cv.trans (by rw [old,v0])
    obtain ⟨t,et,tv,ti,tr,ts,tc,to_⟩ := ih v (fun i=>x i.succ) (fun i=>y i.succ) ((vk _ (by decide)).trans dim) v37
      (by rw [v33]; omega) (by rw [v34];omega) (by rwa [v36])
      (by rw [v33,v36];rw [Nat.succ_mul] at lEnd;omega) (by rw [v34,v36];rw [Nat.succ_mul] at rEnd;omega) lx ly
    have nz : ¬(Guard.zero 37).holds s := by change s.ints 37≠0;omega
    refine ⟨t,?_,?_,fun j h=>(ti j h).trans (vk j h),fun j hj ne=>(tr j hj (v36 ▸ ne)).trans (cells j hj ne),
      ts.trans (vd.2.2.1.trans (ud.2.2.1.trans (cs.trans bs))),
      tc.trans (vd.2.2.2.1.trans (ud.2.2.2.1.trans (cc.trans bc))),
      to_.trans (vd.2.2.2.2.trans (ud.2.2.2.2.trans (co.trans bo)))⟩
    · rw [c35] at eu; rw [u35] at ev
      convert Executes.untilIter nz (ea.seq (eb.seq (ec.seq (eu.seq ev)))) et using 1
      dsimp only [per];ring
    · rw [tv,vv,List.ofFn_succ];rfl

theorem minExec {d n p k} (xs : List Bool) (tape : Tape d n) (s : State) (hk : 0<k) (X : GlobalBands.Raw k p)
    (dim : s.ints 35=p) (cnt : s.ints 37=3400*k) (left : 30≤s.ints 33) (right : 30≤s.ints 34)
    (slot : 30≤s.ints 36) (lEnd : s.ints 33+(3400*k)*p≤s.ints 36) (rEnd : s.ints 34+(3400*k)*p≤s.ints 36)
    (rx : ∀ i : Fin (3400*k),reads s (s.ints 33+i.val*p) ((ScalePilot.makePairs X i).1))
    (ry : ∀ i : Fin (3400*k),reads s (s.ints 34+i.val*p) ((ScalePilot.makePairs X i).2)) :
    let hm := Nat.mul_pos (by decide : 0<3400) hk
    ∃ t, Executes xs tape minimum s t ((MachinePairStats.cost MachineRealFold.sqDist p+8)+(8+(per p*(3400*k)+8))) ∧
      realReg t 36=ScalePilot.pilotMin hm (ScalePilot.makePairs X) ∧
      (∀ j,keep j → t.ints j=s.ints j) ∧ (∀ j,30≤j → j≠s.ints 36 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro hm
  let i0 : Fin (3400*k) := ⟨0,hm⟩
  let f (i : Fin (3400*k)) := ScalePilot.distance (ScalePilot.makePairs X i)
  obtain ⟨a,ea,av,a60,ai,ar,as_,ac,ao⟩ := radiusExec xs tape 33 34 35 s
    (ScalePilot.makePairs X i0).1 (ScalePilot.makePairs X i0).2 (by decide) (by decide) (by decide) dim left right
    (by simpa [i0] using rx i0) (by simpa [i0] using ry i0)
  let b := setR a 36 (realReg a 60)
  have eb : Executes xs tape (.prim (.copy 36 60) rfl) a b 8 := .prim rfl
  have bi (j : ℕ) (h : j<50) : b.ints j=s.ints j := ai j h
  have v0 : realReg b 36=f i0 := by
    simp only [b,setR,realReg,write,ite_true,a60,av,distance];rfl
  have bv (j : ℕ) (hj : 30≤j) (ne : j≠s.ints 36) : b.reals j=s.reals j := by
    change write _ _ _ _=_;rw [ai 36 (by decide)]
    simp [write,ne,ar _ hj]
  have lim (i : Fin (3400*k)) (j : Fin p) := MachineTapeLayout.indexBound i j
  have lx (i : Fin (3400*k)) : reads b (b.ints 33+i.val*p) (ScalePilot.makePairs X i).1 := by
    intro j;rw [bi _ (by decide),bv _ (by omega) (by have := lim i j;omega)];exact rx i j
  have ly (i : Fin (3400*k)) : reads b (b.ints 34+i.val*p) (ScalePilot.makePairs X i).2 := by
    intro j;rw [bi _ (by decide),bv _ (by omega) (by have := lim i j;omega)];exact ry i j
  obtain ⟨t,et,tv,ti,tr,ts,tc,to_⟩ := finite xs tape (3400*k) b _ _ ((bi _ (by decide)).trans dim)
    ((bi _ (by decide)).trans cnt) (by rwa [bi _ (by decide)]) (by rwa [bi _ (by decide)])
    (by rwa [bi _ (by decide)]) (by rwa [bi _ (by decide),bi _ (by decide)]) (by rwa [bi _ (by decide),bi _ (by decide)]) lx ly
  rw [v0] at tv
  refine ⟨t,ea.seq (eb.seq et),tv.trans (MachinePilot.foldMinimum hm f),fun j h=>(ti j h).trans (bi j h.1),
    fun j hj ne=>(tr j hj (bi 36 (by decide) ▸ ne)).trans (bv j hj ne),ts.trans as_,tc.trans ac,to_.trans ao⟩

end SeparatedGMM.MachineInitialBand
