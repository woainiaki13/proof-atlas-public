import SeparatedGMM.MachinePairStats
import SeparatedGMM.MachineNatural

/-! Compute the exact observable ball mask from the two projected endpoints
and the active, previously saved center/radius arrays. -/
noncomputable section
namespace SeparatedGMM.MachineMask
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineNatural MachinePairStats

structure Saved (s t : State) : Prop where
  regs : ∀ j, j<50 → j≠37 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem Saved.trans {s t u : State} (a : Saved s t) (b : Saved t u) : Saved s u :=
  ⟨fun j hi ne=>(b.regs j hi ne).trans (a.regs j hi ne),fun j hi=>(b.reals j hi).trans (a.reals j hi),
    b.samples.trans a.samples,b.coins.trans a.coins,b.output.trans a.output⟩

def clearInside := Stmt.branch (.le 60 34) (.prim (.iconst 37 0) rfl) .skip
def endpoint (i : ℕ) := Stmt.seq (radius i 33 30) clearInside

theorem endpointExec {d n m} (xs : List Bool) (tape : Tape d n) (i : ℕ) (s : State) (x center : Point m) (rad : ℝ)
    (hi : i<50) (cnt : s.ints 30=m) (xl : 30≤s.ints i) (cl : 30≤s.ints 33) (rl : 30≤s.ints 34)
    (rx : reads s (s.ints i) x) (rc : reads s (s.ints 33) center) (rv : realReg s 34=rad) :
    ∃ t, Executes xs tape (endpoint i) s t (MachinePairStats.cost MachineRealFold.sqDist m+24) ∧
      t.ints 37=(if rad<TensorPhysicalArray.dist center x then s.ints 37 else 0) ∧ Saved s t := by
  obtain ⟨u,run,val,pt,ui,ur,us,uc,uo⟩ := radiusExec xs tape i 33 30 s x center hi (by decide) (by decide) cnt xl cl rx rc
  have R : realReg u 34=rad := by change u.reals (u.ints 34)=_; rw [ui 34 (by decide),ur _ rl]; exact rv
  have g : (Guard.le 60 34).holds u ↔ TensorPhysicalArray.dist center x≤rad := by
    change realReg u 60≤realReg u 34 ↔ _
    rw [R]; simp [realReg,pt,val]
  by_cases ok : rad<TensorPhysicalArray.dist center x
  · have pass : Executes xs tape clearInside u u 16 := .no (g.not.mpr ok.not_ge) (.skip _)
    refine ⟨u,?_,by simpa [ok] using ui 37 (by decide),⟨fun j hi _=>ui j hi,ur,us,uc,uo⟩⟩
    exact run.seq pass
  · let t := setI u 37 0
    have zero : Executes xs tape (.prim (.iconst 37 0) rfl) u t 8 := .prim rfl
    refine ⟨t,?_,by simp [t,setI,write,ok],⟨?_,ur,us,uc,uo⟩⟩
    · exact run.seq (Executes.yes (g.mpr (le_of_not_gt ok)) zero)
    · intro j hj h37; simp [t,setI,write,h37,ui j hj]

def next := Stmt.seq (MachineNatural.add 33 30 38) (inc 34)
def body := Stmt.seq (endpoint 31) (.seq (endpoint 32) next)
def scan := countdown 36 body

structure Moved (s t : State) (m h : ℕ) : Prop where
  center : t.ints 33=s.ints 33+h*m
  radius : t.ints 34=s.ints 34+h
  regs : ∀ j, j<50 → j≠33 → j≠34 → j≠36 → j≠37 → j≠38 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

abbrev survives {m} (rad : ℝ) (center x y : Point m) := rad<TensorPhysicalArray.dist center x ∧ rad<TensorPhysicalArray.dist center y

theorem one {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (x y center : Point m) (rad : ℝ)
    (cnt : s.ints 30=m) (xl : 30≤s.ints 31) (yl : 30≤s.ints 32) (cl : 30≤s.ints 33) (rl : 30≤s.ints 34)
    (rx : reads s (s.ints 31) x) (ry : reads s (s.ints 32) y) (rc : reads s (s.ints 33) center)
    (rv : realReg s 34=rad) :
    ∃ t, Executes xs tape body s t (2*MachinePairStats.cost MachineRealFold.sqDist m+32*m+72) ∧
      (t.ints 37=if survives rad center x y then s.ints 37 else 0) ∧ Moved s t m 1 ∧ t.ints 36=s.ints 36 := by
  classical
  obtain ⟨a,ha,va,fa⟩ := endpointExec xs tape 31 s x center rad (by decide) cnt xl cl rl rx rc rv
  have ai (j : ℕ) (hj : j<50) (ne : j≠37) := fa.regs j hj ne
  have ar (j : ℕ) (hi : 30≤j) := fa.reals j hi
  have transfer {j : ℕ} {v : Point m} (hi : j<50) (neq : j≠37) (lo : 30≤s.ints j) (h : reads s (s.ints j) v) :
      reads a (a.ints j) v := by
    intro p
    rw [ai j hi neq,ar _ (by omega),h p]
  have ra : realReg a 34=rad := by change a.reals (a.ints 34)=_; rw [ai 34 (by decide) (by decide),ar _ rl]; exact rv
  obtain ⟨b,hb,vb,fb⟩ := endpointExec xs tape 32 a y center rad (by decide) ((ai 30 (by decide) (by decide)).trans cnt)
    (by rwa [ai 32 (by decide) (by decide)]) (by rwa [ai 33 (by decide) (by decide)]) (by rwa [ai 34 (by decide) (by decide)])
    (transfer (by decide) (by decide) yl ry) (transfer (by decide) (by decide) cl rc) ra
  let both := fa.trans fb
  obtain ⟨c,hc,cv,ci,cd⟩ := MachineNatural.addExec xs tape 33 30 38 b (by decide)
  have bm := (both.regs 30 (by decide) (by decide)).trans cnt
  rw [bm] at hc cv
  let t := setI c 34 (c.ints 34+1)
  have ht : Executes xs tape (inc 34) c t 8 := .prim rfl
  have si (j : ℕ) (h : j<50) (h33 : j≠33) (h34 : j≠34) (h37 : j≠37) (h38 : j≠38) :
      t.ints j=s.ints j := by simp [t,setI,write,h34,ci j h38 h33,both.regs j h h37]
  refine ⟨t,?_,?_,⟨?_,?_,fun j hi h33 h34 _ h37 h38=>si j hi h33 h34 h37 h38,fun j hi=>(congrFun cd.1 j).trans (both.reals j hi),
    cd.2.2.1.trans both.samples,cd.2.2.2.1.trans both.coins,cd.2.2.2.2.trans both.output⟩,si 36 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · convert ha.seq (hb.seq (hc.seq ht)) using 1; omega
  · simp only [t,setI,write,show (37:ℕ)≠34 by decide,if_false,ci 37 (by decide) (by decide),vb,va]
    by_cases h : rad<TensorPhysicalArray.dist center x <;> by_cases h' : rad<TensorPhysicalArray.dist center y <;> simp [survives,h,h']
  · simp [t,setI,write,cv,both.regs 33 (by decide) (by decide)]
  · simp [t,setI,write,ci 34 (by decide) (by decide),both.regs 34 (by decide) (by decide)]

def centersAt {m H : ℕ} (s : State) (base : ℕ) (c : Fin H → Point m) :=
  ∀ (j : Fin H) (i : Fin m), s.reals (base+(j:ℕ)*m+i)=c j i

def scanCost (m : ℕ) := 2*MachinePairStats.cost MachineRealFold.sqDist m+32*m+96

theorem scanExec {d n m} (xs : List Bool) (tape : Tape d n) (H : ℕ) (centers : Fin H → Point m) (rads : Fin H → ℝ)
    (s : State) (x y : Point m) (count : s.ints 36=H) (dim : s.ints 30=m)
    (xl : 30≤s.ints 31) (yl : 30≤s.ints 32) (cl : 30≤s.ints 33) (rl : 30≤s.ints 34)
    (rx : reads s (s.ints 31) x) (ry : reads s (s.ints 32) y)
    (rc : centersAt s (s.ints 33) centers) (rv : reads s (s.ints 34) rads) :
    ∃ t, Executes xs tape scan s t (scanCost m*H+8) ∧ Moved s t m H ∧
      t.ints 37=(if ∀ i, survives (rads i) (centers i) x y then s.ints 37 else 0) := by
  classical
  induction H generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 36) count,
      ⟨by simp,by simp,fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩,by simp⟩
  | succ H ih =>
    let a := setI s 36 H
    have ai (j : ℕ) (h : j≠36) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have dec_ : Executes xs tape (.prim (.dec 36) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,count]
    have ac (i : Fin m) : a.reals (a.ints 33+i)=centers 0 i := by simpa [a,setI,write] using rc 0 i
    have av : realReg a 34=rads 0 := by simpa [realReg,a,setI,write] using rv 0
    obtain ⟨b,step,flag,f,b36⟩ := one xs tape a x y (centers 0) (rads 0) (by rwa [ai _ (by decide)])
      (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)])
      (by rwa [ai _ (by decide)]) (by rwa [ai _ (by decide)]) ac av
    have bm : b.ints 36=H := by simpa [a,setI,write] using b36
    have bj (j : ℕ) (hi : j<50) (a33 : j≠33) (a34 : j≠34) (a36 : j≠36) (a37 : j≠37) (a38 : j≠38) :=
      (f.regs j hi a33 a34 a36 a37 a38).trans (ai j a36)
    have br (j : ℕ) (hi : 30≤j) : b.reals j=s.reals j := f.reals j hi
    have b33 : b.ints 33=s.ints 33+m := by simpa [ai] using f.center
    have b34 : b.ints 34=s.ints 34+1 := by simpa [ai] using f.radius
    have readB (j : ℕ) (eq : b.ints j=s.ints j) (lo : 30≤s.ints j) (z : Point m) (r : reads s (s.ints j) z) :
        reads b (b.ints j) z := fun i => by rw [eq,br _ (by omega),r i]
    have b31 := bj 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b32 := bj 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t,tail,g,result⟩ := ih (fun i=>centers i.succ) (fun i=>rads i.succ) b bm
      ((bj 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim)
      (by rwa [b31]) (by rwa [b32]) (by omega) (by omega) (readB 31 b31 xl x rx) (readB 32 b32 yl y ry)
      (by intro j i; rw [b33,br _ (by omega)]; simpa +arith [Nat.succ_mul] using rc j.succ i)
      (by intro j; rw [b34,br _ (by omega)]; simpa +arith using rv j.succ)
    have nz : ¬(Guard.zero 36).holds s := by change s.ints 36≠0; omega
    refine ⟨t,?_,⟨by rw [g.center,b33,Nat.succ_mul H m]; omega,by rw [g.radius,b34]; omega,?_,?_,
      g.samples.trans f.samples,g.coins.trans f.coins,g.output.trans f.output⟩,?_⟩
    · convert Executes.untilIter nz (dec_.seq step) tail using 1; unfold scanCost; ring
    · intro j lim h33 h34 h36 h37 h38
      exact (g.regs j lim h33 h34 h36 h37 h38).trans (bj j lim h33 h34 h36 h37 h38)
    · intro j lim; exact (g.reals j lim).trans (br j lim)
    · rw [result,flag,ai _ (by decide)]
      by_cases h : survives (rads 0) (centers 0) x y
      · by_cases rest : ∀ i : Fin H, survives (rads i.succ) (centers i.succ) x y
        · have full : ∀ i, survives (rads i) (centers i) x y := Fin.forall_fin_succ.mpr ⟨h,rest⟩
          simp only [if_pos rest,if_pos h,if_pos full]
        · have fail : ¬∀ i, survives (rads i) (centers i) x y := fun h => rest (fun i=>h i.succ)
          simp only [if_neg rest,if_neg fail]
      · have fail : ¬∀ i, survives (rads i) (centers i) x y := fun H=>h (H 0)
        simp only [if_neg h,if_neg fail,ite_self]

def start := Stmt.branch (.le 60 35) (.prim (.iconst 37 1) rfl) (.prim (.iconst 37 0) rfl)
def code := Stmt.seq (radius 31 32 30) (.seq start scan)

theorem maskExec {d n m H} (xs : List Bool) (tape : Tape d n) (M : PhysicalMask.Mask m H) (x y : Point m)
    (s : State) (count : s.ints 36=H) (dim : s.ints 30=m) (xl : 30≤s.ints 31) (yl : 30≤s.ints 32)
    (cl : 30≤s.ints 33) (rl : 30≤s.ints 34) (ll : 30≤s.ints 35)
    (rx : reads s (s.ints 31) x) (ry : reads s (s.ints 32) y) (rc : centersAt s (s.ints 33) M.c)
    (rv : reads s (s.ints 34) (TensorPhysicalArray.radii M)) (limit : realReg s 35=TensorPhysicalArray.pairLimit M) :
    ∃ t c, Executes xs tape code s t c ∧ c≤MachinePairStats.cost MachineRealFold.sqDist m+scanCost m*H+40 ∧
      t.ints 37=(TensorPhysicalArray.mask M x y).toNat ∧ Moved s t m H := by
  classical
  obtain ⟨u,run,dist,pt,ui,ur,us,uc,uo⟩ := radiusExec xs tape 31 32 30 s x y (by decide) (by decide) (by decide) dim xl yl rx ry
  have lim : realReg u 35=TensorPhysicalArray.pairLimit M := by change u.reals (u.ints 35)=_; rw [ui _ (by decide),ur _ ll]; exact limit
  have g : (Guard.le 60 35).holds u ↔ TensorPhysicalArray.dist y x≤TensorPhysicalArray.pairLimit M := by
    change realReg u 60≤realReg u 35 ↔ _
    rw [lim]; simp [realReg,pt,dist]
  let flag := decide (TensorPhysicalArray.dist y x≤TensorPhysicalArray.pairLimit M)
  let v := setI u 37 flag.toNat
  have init : ∃ c, Executes xs tape start u v c ∧ c≤24 := by
    by_cases yes : TensorPhysicalArray.dist y x≤TensorPhysicalArray.pairLimit M
    · have cmd : Executes xs tape (.prim (.iconst 37 1) rfl) u v 8 := by simp only [v,flag,decide_eq_true yes,Bool.toNat_true]; exact .prim rfl
      exact ⟨_,Executes.yes (g.mpr yes) cmd,by decide⟩
    · have cmd : Executes xs tape (.prim (.iconst 37 0) rfl) u v 8 := by simp only [v,flag,decide_eq_false yes,Bool.toNat_false]; exact .prim rfl
      exact ⟨_,Executes.no (g.not.mpr yes) cmd,by decide⟩
  obtain ⟨c,startRun,cb⟩ := init
  have vi (i : ℕ) (hi : i<50) (diff : i≠37) : v.ints i=s.ints i := by simp [v,setI,write,diff,ui i hi]
  have get {j q : ℕ} {z : Fin q → ℝ} (hj : j<50) (diff : j≠37) (lo : 30≤s.ints j) (rd : reads s (s.ints j) z) :
      reads v (v.ints j) z := by intro i; rw [vi j hj diff]; exact (ur _ (by omega)).trans (rd i)
  obtain ⟨t,tail,mt,result⟩ := scanExec xs tape H M.c (TensorPhysicalArray.radii M) v x y
    ((vi _ (by decide) (by decide)).trans count) ((vi _ (by decide) (by decide)).trans dim)
    (by rwa [vi _ (by decide) (by decide)]) (by rwa [vi _ (by decide) (by decide)])
    (by rwa [vi _ (by decide) (by decide)]) (by rwa [vi _ (by decide) (by decide)])
    (get (by decide) (by decide) xl rx) (get (by decide) (by decide) yl ry)
    (by intro j i; rw [vi 33 (by decide) (by decide)]; exact (ur _ (by omega)).trans (rc j i))
    (get (by decide) (by decide) rl rv)
  have allEq : (List.finRange H).all (fun i=>decide (TensorPhysicalArray.radii M i<TensorPhysicalArray.dist (M.c i) x) &&
      decide (TensorPhysicalArray.radii M i<TensorPhysicalArray.dist (M.c i) y))=true ↔
      ∀ i, survives (TensorPhysicalArray.radii M i) (M.c i) x y := by simp [List.all_eq_true,survives]
  refine ⟨t,_,run.seq (startRun.seq tail),by omega,?_,⟨by rw [mt.center,vi _ (by decide) (by decide)],
    by rw [mt.radius,vi _ (by decide) (by decide)],fun j hi a b c d e=>(mt.regs j hi a b c d e).trans (vi _ hi d),
    fun j hi=>(mt.reals j hi).trans (ur j hi),mt.samples.trans us,mt.coins.trans uc,mt.output.trans uo⟩⟩
  rw [result]
  change (if _ then (write u.ints 37 flag.toNat) 37 else 0)=_
  by_cases good : ∀ i, survives (TensorPhysicalArray.radii M i) (M.c i) x y
  · rw [if_pos good]
    simp only [write,TensorPhysicalArray.mask,allEq.mpr good,Bool.true_and]; rfl
  · have bad := Bool.eq_false_iff.mpr (allEq.not.mpr good)
    rw [if_neg good]
    simp only [TensorPhysicalArray.mask,bad,Bool.false_and,Bool.toNat_false]

end SeparatedGMM.MachineMask
