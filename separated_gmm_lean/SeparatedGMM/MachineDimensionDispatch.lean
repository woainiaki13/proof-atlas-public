import SeparatedGMM.MachinePublicNat
import SeparatedGMM.MachineUpperFrame
import SeparatedGMM.MachineCast
import SeparatedGMM.ProjectedCoarse

/-! The actual public dispatch from d,k,s,R: min(d,k), ceiling log base two,
the dimension cutoff, and branch flag. Permanent integer metadata begins at
1024. Its control flow has exactly the same result for every observed tape. -/
noncomputable section
namespace SeparatedGMM.MachineDimensionDispatch
open Machine MachineCompiler MachineInput MachineNatural MachineSigns MachinePublicNat MachineGaussianBatch

def setup : List Assignment := [.const 810 2,.const 811 3,.const 812 4,.const 1026 0]
def start := Stmt.seq (assignments setup) (.seq (.prim (.literal 811 1) rfl) (.prim (.literal 812 2) rfl))
def logCmd := Stmt.seq (MachineCast.cast 1025 2) (.seq start (MachineGeometricScan.code 810 811 812 1026))

theorem logExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    let N := s.ints 1025
    ∃ t, Executes xs tape logCmd s t ((32*N+48)+(48+(32*Nat.clog 2 N+8))) ∧ t.ints 1026=Nat.clog 2 N ∧
      (∀ j, (j<49 ∨ 812<j) → j≠1026 → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro N
  obtain ⟨u,eu,u2,_,ui,_,us,uc,uo⟩ := MachineCast.castExec xs tape s 1025 2 (by decide)
  let v := assigned u setup
  let w := setR v 811 1
  let y := setR w 812 2
  have ev := assignmentsExec xs tape setup u
  have ew : Executes xs tape (.prim (.literal 811 1) rfl) v w 8 := by apply Executes.prim; simp [step,place,w,setR]
  have ey : Executes xs tape (.prim (.literal 812 2) rfl) w y 8 := by apply Executes.prim; simp [step,place,y,setR]
  have yy : Executes xs tape start u y 48 := ev.seq (ew.seq ey)
  have y810 : y.ints 810=2 := rfl
  have y811 : y.ints 811=3 := rfl
  have y812 : y.ints 812=4 := rfl
  have y0 : realReg y 810=(N:ℝ) := by simpa [realReg,y,w,setR,y810,v,setup,assigned,Assignment.act,setI,write,N] using u2
  have y1 : realReg y 811=1*(2:ℝ)^0 := by norm_num [realReg,y,w,setR,v,assigned,setup,Assignment.act,setI,write]
  have y2 : realReg y 812=2 := by norm_num [realReg,y,w,setR,v,assigned,setup,Assignment.act,setI,write]
  obtain ⟨t,et,tc,_,f⟩ := MachineGeometricScan.exec xs tape 810 811 812 1026
    (by decide) (by decide) (by decide) 1 2 (N:ℝ) (Nat.clog 2 N)
    (MachineGeometricScan.clogSpec N).1 (MachineGeometricScan.clogSpec N).2 0 (Nat.zero_le _) y
    (by rw [y810,y811]; decide) (by rw [y812,y811]; decide) y0 y1 y2 rfl
  refine ⟨t,by simpa only [Nat.sub_zero] using eu.seq (yy.seq et),tc,?_,f.samples.trans us,f.coins.trans uc,f.out.trans uo⟩
  intro j hj j6
  rw [f.ints j j6]
  have uy : y.ints j=u.ints j := by
    have j0 : j≠810 := by omega
    have j1 : j≠811 := by omega
    have j2 : j≠812 := by omega
    simp [y,w,v,assigned,setup,Assignment.act,setR,setI,write,j0,j1,j2,j6]
  rw [uy]
  rcases hj with lo|hi
  · exact ui j lo
  · exact MachineUpperFrame.keep eu (bound:=52) (by decide) (by omega)

def cutoffFactor := PhaseBudget.cutoff*PhaseBudget.aspect*1024
def dimFlag := Stmt.branch (.zero 824) (.prim (.iconst 1028 1) rfl) (.prim (.iconst 1028 0) rfl)
def classify := Stmt.seq (.prim (.iconst 820 cutoffFactor) rfl)
  (.seq (mul 1027 820 1026 821 822) (.seq (sub 824 1027 1024 825) dimFlag))

theorem classifyExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    let p := s.ints 1024
    let z := s.ints 1026
    ∃ t c, Executes xs tape classify s t c ∧ c≤(40+32*z)*cutoffFactor+32*p+80 ∧
      t.ints 1027=cutoffFactor*z ∧ t.ints 1028=(if cutoffFactor*z≤p then 1 else 0) ∧
      (∀ j,(j<820 ∨ 825<j) → j≠1027→j≠1028→t.ints j=s.ints j) ∧ SameData s t := by
  intro p z
  let u := setI s 820 cutoffFactor
  have eu : Executes xs tape (.prim (.iconst 820 cutoffFactor) rfl) s u 8 := .prim rfl
  obtain ⟨v,ev,vt,vi,vd⟩ := mulExec xs tape 1027 820 1026 821 822 u (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have ut : u.ints 820=cutoffFactor := by simp [u,setI,write]
  have uz : u.ints 1026=z := by simp [u,setI,write,z]
  rw [ut,uz] at ev vt
  have vp : v.ints 1024=p := by rw [vi 1024 (by decide) (by decide) (by decide)]; simp [u,setI,write,p]
  obtain ⟨w,ew,th,wi,wd⟩ := subExec xs tape 824 1027 1024 825 (by decide) (by decide) v
  rw [vp] at ew; rw [vt,vp] at th
  have wt : w.ints 1027=cutoffFactor*z := (wi 1027 (by decide) (by decide)).trans vt
  have keep (j) (hj : j<820 ∨ 825<j) (h7 : j≠1027) : w.ints j=s.ints j := by
    rw [wi j (by omega) (by omega),vi j h7 (by omega) (by omega)]; simp [u,setI,write,show j≠820 by omega]
  by_cases lo : cutoffFactor*z≤p
  · let t := setI w 1028 1
    have et : Executes xs tape (.prim (.iconst 1028 1) rfl) w t 8 := .prim rfl
    have g : (Guard.zero 824).holds w := by change w.ints 824=0; omega
    refine ⟨t,_,eu.seq (ev.seq (ew.seq (.yes g et))),by omega,?_,?_,?_,vd.trans wd⟩
    · simpa [t,setI,write] using wt
    · simp [t,setI,write,lo]
    · intro j hj j7 j8; simpa [t,setI,write,j8] using keep j hj j7
  · let t := setI w 1028 0
    have et : Executes xs tape (.prim (.iconst 1028 0) rfl) w t 8 := .prim rfl
    have g : ¬(Guard.zero 824).holds w := by change w.ints 824≠0; omega
    refine ⟨t,_,eu.seq (ev.seq (ew.seq (.no g et))),by omega,?_,?_,?_,vd.trans wd⟩
    · simpa [t,setI,write] using wt
    · simp [t,setI,write,lo]
    · intro j hj j7 j8; simpa [t,setI,write,j8] using keep j hj j7

def header := Stmt.seq (minCmd 1024 0 1) (.seq (mul 1025 2 3 821 822) (.seq logCmd classify))
def dispatch (low high : Stmt) := Stmt.branch (.zero 1028) low high

theorem headerExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k S R : ℕ)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rs : s.ints 2=S) (rR : s.ints 3=R) :
    let p := min d k
    let z := ProjectedCoarse.z S R
    ∃ t c, Executes xs tape header s t c ∧
      c≤(32*k+48)+((40+32*R)*S+24)+(32*(S*R)+104+32*z)+((40+32*z)*cutoffFactor+32*p+80) ∧
      t.ints 1024=p ∧ t.ints 1025=S*R ∧ t.ints 1026=z ∧
      t.ints 1028=(if ProjectedCoarse.high p S R then 1 else 0) ∧ (∀ j<5,t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro p z
  obtain ⟨u,c1,eu,b1,uP,ui,ud⟩ := minExec xs tape 1024 0 1 (by decide) (by decide) s
  rw [rk] at b1; rw [rd,rk] at uP
  obtain ⟨v,ev,vN,vi,vd⟩ := mulExec xs tape 1025 2 3 821 822 u (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have us := (ui 2 (by decide) (by decide) (by decide)).trans rs
  have ur := (ui 3 (by decide) (by decide) (by decide)).trans rR
  rw [us,ur] at vN ev
  have vp : v.ints 1024=p := (vi 1024 (by decide) (by decide) (by decide)).trans uP
  obtain ⟨w,ew,wz,wi,ws,wc,wo⟩ := logExec xs tape v
  have wz' : w.ints 1026=z := by rwa [vN] at wz
  rw [vN] at ew
  have wp : w.ints 1024=p := (wi 1024 (by decide) (by decide)).trans vp
  have wn : w.ints 1025=S*R := (wi 1025 (by decide) (by decide)).trans vN
  obtain ⟨t,c4,et,b4,_,tf,ti,td⟩ := classifyExec xs tape w
  rw [wp,wz'] at b4 tf
  have zero : cutoffFactor*z=PhaseBudget.cutoff*(PhaseBudget.aspect*PhaseBudget.depth (ProjectedCoarse.z S R)) := by
    unfold cutoffFactor PhaseBudget.depth z; ring
  refine ⟨t,_,eu.seq (ev.seq (ew.seq et)),?_,(ti _ (by decide) (by decide) (by decide)).trans wp,
    (ti _ (by decide) (by decide) (by decide)).trans wn,(ti _ (by decide) (by decide) (by decide)).trans wz',
    ?_,?_,td.2.2.1.trans (ws.trans (vd.2.2.1.trans ud.2.2.1)),
    td.2.2.2.1.trans (wc.trans (vd.2.2.2.1.trans ud.2.2.2.1)),
    td.2.2.2.2.trans (wo.trans (vd.2.2.2.2.trans ud.2.2.2.2))⟩
  · change c1+(_+(_+c4))≤_; dsimp only [z,ProjectedCoarse.z] at *; omega
  · rw [tf,zero]; rfl
  · intro j hj; exact (ti j (by omega) (by omega) (by omega)).trans
      ((wi j (by omega) (by omega)).trans ((vi j (by omega) (by omega) (by omega)).trans (ui j (by omega) (by omega) (by omega))))

end SeparatedGMM.MachineDimensionDispatch
