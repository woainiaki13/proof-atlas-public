import SeparatedGMM.MachineNearestScalar
/-! Lowest-index tie breaking in the finite register machine's
nearest-center scan across one observation. -/
namespace SeparatedGMM.MachineBasinNearest
open Machine MachineCompiler MachineInput MachineOutput MachineSigns
open scoped BigOperators
variable {k d : ℕ}

structure First (f : Fin k → ℝ) (n : ℕ) (b : Fin k) : Prop where
  before : b.val<n
  minimum : ∀ j : Fin k,j.val<n → f b≤f j
  first : ∀ j : Fin k,j.val<n → f j≤f b → b≤j

theorem firstZero (hk : 0<k) (f : Fin k → ℝ) : First f 1 ⟨0,hk⟩ := by
  refine ⟨Nat.zero_lt_one,fun j h => ?_,fun j _ _ => Nat.zero_le j.val⟩
  have e : j=⟨0,hk⟩ := Fin.ext (show j.val=0 by omega); rw [e]

theorem firstNext (f : Fin k → ℝ) (i : Fin k) (b : Fin k) (h : First f i.val b) :
    First f (i.val+1) (if f b≤f i then b else i) := by
  split_ifs with shorter
  · refine ⟨by have := h.before; omega,?_,?_⟩
    · intro j hj; rcases Nat.lt_or_ge j.val i.val with hi|hi
      · exact h.minimum j hi
      · exact (show j=i from Fin.ext (by omega)) ▸ shorter
    · intro j hj v; rcases Nat.lt_or_ge j.val i.val with hi|hi
      · exact h.first j hi v
      · change b.val≤j.val; have := h.before; omega
  · refine ⟨by omega,?_,?_⟩
    · intro j hj; rcases Nat.lt_or_ge j.val i.val with hi|hi
      · exact (le_of_lt (lt_of_not_ge shorter)).trans (h.minimum j hi)
      · exact (show j=i from Fin.ext (by omega)) ▸ le_rfl
    · intro j hj e; by_contra no
      have hi : j.val < i.val := lt_of_not_ge no
      exact shorter ((h.minimum j hi).trans e)

theorem firstNearest (hk : 0<k) (c : Fin k → Point d) (x : Point d) (b : Fin k)
    (h : First (fun i=>BasinNearest.sqDist x (c i)) k b) : b=BasinNearest.nearest hk c x := by
  let S := Finset.univ.filter (fun i => ∀ j,BasinNearest.comparisons c x i j=true)
  have hb : b∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j=>decide_eq_true (h.minimum j j.isLt)⟩
  have ne : S.Nonempty := ⟨b,hb⟩
  have eq : BasinNearest.nearest hk c x=S.min' ne := dif_pos ne
  apply le_antisymm
  · exact h.first _ (Fin.isLt _) (BasinNearest.nearestSpec hk c x b)
  · rw [eq]; exact S.min'_le b hb

def yesOps : List Atom := [.mov 484 484,.mov 484 484,.mov 484 484]
def noOps : List Atom := [.copy 484 482,.copy 487 486]
def choose := Stmt.branch (.le 484 482) (block yesOps) (block noOps)

theorem chooseExec {D n} (xs : List Bool) (tape : Tape D n) (s : State) (r0 : s.ints 482=0)
    (r2 : s.ints 484=2) (r4 : s.ints 486=4) (r5 : s.ints 487=5) :
    ∃ t, Executes xs tape choose s t 32 ∧ IO s t ∧ t.ints=s.ints ∧
      (∀ j, j≠2 → j≠5 → t.reals j=s.reals j) ∧
      t.reals 2=(if s.reals 2≤s.reals 0 then s.reals 2 else s.reals 0) ∧
      t.reals 5=(if s.reals 2≤s.reals 0 then s.reals 5 else s.reals 4) := by
  by_cases h : s.reals 2≤s.reals 0
  · have test : (Guard.le 484 482).holds s := by simpa [Guard.holds,r0,r2] using h
    let t := runBlock yesOps s
    refine ⟨t,.yes test (blockExec xs tape yesOps s),runIO _ _,?_,fun _ _ _=>rfl,by simp [h,t,runBlock,yesOps,Atom.act,setI],by simp [h,t,runBlock,yesOps,Atom.act,setI]⟩
    funext j; simp [t,runBlock,yesOps,Atom.act,setI,write]; split_ifs with a; exact a ▸ rfl; rfl
  · have test : ¬(Guard.le 484 482).holds s := by simpa [Guard.holds,r0,r2] using h
    let t := runBlock noOps s
    refine ⟨t,.no test (blockExec xs tape noOps s),runIO _ _,rfl,?_,?_,?_⟩
    · intro j hj hj'; simp [t,runBlock,noOps,Atom.act,setR,write,r2,r5,hj,hj']
    · simp [t,runBlock,noOps,Atom.act,setR,write,r0,r2,r4,r5,realReg,h]
    · simp [t,runBlock,noOps,Atom.act,setR,write,r0,r2,r4,r5,realReg,h]

def startOps : List Atom := [.mov 476 474,.mov 477 471,.dec 477,.lit 486 0,.lit 487 0]
def advanceOps : List Atom := [.add 486 486 485]
def iterate := Stmt.seq (block advanceOps) (.seq distance choose)
def seedOps : List Atom := [.copy 484 482]
def classify := Stmt.seq (block startOps) (.seq distance (.seq (block seedOps) (countdown 477 iterate)))
def rowCost (k d : ℕ) := 40+distCost d+8+((8+distCost d+32+24)*(k-1)+8)

structure Ready (s : State) : Prop where
  ptr : ∀ i : Fin 6,s.ints (482+i.val)=i.val
  unit : s.reals 3=1

structure RowFrame (s t : State) : Prop extends IO s t where
  ints : ∀ j, j≠476 → j≠477 → j≠480 → j≠481 → t.ints j=s.ints j
  cells : ∀ j, j=3 ∨ 6≤j → t.reals j=s.reals j

private structure Inv (s u : State) (d i : ℕ) (f : Fin k → ℝ) : Prop extends RowFrame s u where
  center : u.ints 476=s.ints 474+(i+1)*d
  endRow : u.ints 480=s.ints 473+d
  current : u.reals 4=i
  best : ∃ b, First f (i+1) b ∧ u.reals 2=f b ∧ u.reals 5=(b.val:ℝ)

theorem classifyExec {D n} (xs : List Bool) (tape : Tape D n) (s : State)
    (hk : 0<k) (x : Point d) (c : Fin k → Point d) (ready : Ready s)
    (dim : s.ints 472=d) (width : s.ints 471=k) (baseX : 6≤s.ints 473) (baseC : 6≤s.ints 474)
    (row : ∀ j : Fin d,s.reals (s.ints 473+j.val)=x j)
    (centers : ∀ i : Fin k,∀ j : Fin d,s.reals (s.ints 474+i.val*d+j.val)=c i j) :
    ∃ t, Executes xs tape classify s t (rowCost k d) ∧ RowFrame s t ∧ t.ints 480=s.ints 473+d ∧
      t.reals 5=((BasinNearest.nearest hk c x).val:ℝ) := by
  have p0 := ready.ptr ⟨0,by decide⟩
  have p1 := ready.ptr ⟨1,by decide⟩
  have p2 := ready.ptr ⟨2,by decide⟩
  have p3 := ready.ptr ⟨3,by decide⟩
  have p4 := ready.ptr ⟨4,by decide⟩
  have p5 := ready.ptr ⟨5,by decide⟩
  change s.ints 482=0 at p0; change s.ints 483=1 at p1; change s.ints 484=2 at p2
  change s.ints 485=3 at p3; change s.ints 486=4 at p4; change s.ints 487=5 at p5
  let f := fun (j : Fin k) => BasinNearest.sqDist x (c j)
  let a := runBlock startOps s
  have ai (j) (h₁ : j≠476) (h₂ : j≠477) : a.ints j=s.ints j := by
    simp [a,startOps,runBlock,Atom.act,setI,setR,write,h₁,h₂]
  have ax : a.ints 473=s.ints 473 := ai _ (by decide) (by decide)
  have ac : a.ints 476=s.ints 474 := by simp [a,startOps,runBlock,Atom.act,setI,setR,write]
  have ar (j : ℕ) (h₁ : j≠4) (h₂ : j≠5) : a.reals j=s.reals j := by
    simp [a,startOps,runBlock,Atom.act,setI,setR,write,p4,p5,h₁,h₂]
  obtain ⟨b,eb,fb,bval⟩ := distanceExec xs tape d a ((ai _ (by decide) (by decide)).trans dim)
    ((ai _ (by decide) (by decide)).trans p0) ((ai _ (by decide) (by decide)).trans p1)
    (by rw [ax]; omega) (by rw [ac]; omega)
  have bi (j) (h₁ : j≠476) (h₂ : j≠477) (h₃ : j≠480) (h₄ : j≠481) :=
    (fb.ints j h₃ h₁ h₄).trans (ai j h₁ h₂)
  have br (j : ℕ) (hj : 6≤j) := (fb.cells j (by omega)).trans (ar j (by omega) (by omega))
  have bc : b.ints 484=2 := (bi _ (by decide) (by decide) (by decide) (by decide)).trans p2
  have ba : b.ints 482=0 := (bi _ (by decide) (by decide) (by decide) (by decide)).trans p0
  let init := runBlock seedOps b
  have it : RowFrame s init :=
    ⟨(runIO startOps s).trans (fb.toIO.trans (runIO seedOps b)),bi,fun j hj => by
      change write b.reals (b.ints 484) _ j=s.reals j
      rw [bc]; rcases hj with rfl|hh
      · simpa [write] using (fb.cells 3 (by decide)).trans (ar 3 (by decide) (by decide))
      · simpa [write,show j≠2 by omega] using br j hh⟩
  have score₀ : b.reals 0=f ⟨0,hk⟩ := by
    rw [bval]; apply Finset.sum_congr rfl; intro j _
    rw [ax,ac,ar _ (by omega) (by omega),ar _ (by omega) (by omega),row j]
    simp [show s.reals (s.ints 474+j.val)=c ⟨0,hk⟩ j by simpa using centers ⟨0,hk⟩ j]
  have initial : Inv s init d 0 f := by
    refine ⟨it,by simpa [init,seedOps,runBlock,Atom.act,setR,ac] using fb.center,
      by simpa [init,seedOps,runBlock,Atom.act,setR,ax] using fb.row,?_,⟨⟨0,hk⟩,firstZero hk f,?_,?_⟩⟩
    · simp [init,runBlock,seedOps,Atom.act,setR,write,bc,fb.cells 4 (by decide),a,startOps,setI,p4,p5]
    · simp [init,runBlock,seedOps,Atom.act,setR,write,ba,bc,realReg,score₀]
    · simp [init,runBlock,seedOps,Atom.act,setR,write,bc,fb.cells 5 (by decide),a,startOps,setI,p4,p5]
  have cnt : init.ints 477=(k-1)-0 := by
    change b.ints 477=_
    rw [fb.ints _ (by decide) (by decide) (by decide)]
    simp [a,startOps,runBlock,Atom.act,setI,setR,write,width]
  have one (i : ℕ) (hi : i<k-1) (u : State) (h : Inv s u d i f) (cu : u.ints 477=(k-1)-i) :
      ∃ t, Executes xs tape iterate (setI u 477 ((k-1)-(i+1))) t (8+distCost d+32) ∧
        Inv s t d (i+1) f ∧ t.ints 477=(k-1)-(i+1) := by
    let j : Fin k := ⟨i+1,by omega⟩
    let v := setI u 477 ((k-1)-(i+1))
    let w := runBlock advanceOps v
    have ui (j) (hj₁ : j≠476) (hj₂ : j≠477) (hj₃ : j≠480) (hj₄ : j≠481) := h.ints j hj₁ hj₂ hj₃ hj₄
    have wi (q) (hn : q≠477) : w.ints q=u.ints q := by simp [w,v,advanceOps,runBlock,Atom.act,setI,setR,write,hn]
    have fixed (q) (a₁ : q≠476) (a₂ : q≠477) (a₃ : q≠480) (a₄ : q≠481) := (wi q a₂).trans (ui q a₁ a₂ a₃ a₄)
    have w4 := (ui 486 (by decide) (by decide) (by decide) (by decide)).trans p4
    have w3 := (ui 485 (by decide) (by decide) (by decide) (by decide)).trans p3
    have wx : w.ints 473=s.ints 473 := fixed _ (by decide) (by decide) (by decide) (by decide)
    have wc : w.ints 476=s.ints 474+(i+1)*d := (wi 476 (by decide)).trans h.center
    have wr (q : ℕ) (hne : q≠4) : w.reals q=u.reals q := by
      simp [w,v,advanceOps,runBlock,Atom.act,setI,setR,write,w4,hne]
    have wr4 : w.reals 4=(j.val:ℝ) := by
      simp [w,v,advanceOps,runBlock,Atom.act,setI,setR,write,w4,w3,realReg,h.current,h.cells 3 (Or.inl rfl),ready.unit,j]
    obtain ⟨o,eo,fo,score⟩ := distanceExec xs tape d w
      ((fixed _ (by decide) (by decide) (by decide) (by decide)).trans dim)
      ((fixed _ (by decide) (by decide) (by decide) (by decide)).trans p0)
      ((fixed _ (by decide) (by decide) (by decide) (by decide)).trans p1)
      (by rw [wx]; omega) (by rw [wc]; omega)
    have oi (q) (a₁ : q≠476) (a₂ : q≠477) (a₃ : q≠480) (a₄ : q≠481) :=
      (fo.ints q a₃ a₁ a₄).trans (fixed q a₁ a₂ a₃ a₄)
    have oc (q : ℕ) (hq : 6≤q) := (wr q (by omega)).trans (h.cells q (Or.inr hq))
    have score' : o.reals 0=f j := by
      rw [score]; apply Finset.sum_congr rfl; intro z _
      rw [wx,wc,oc _ (by omega),oc _ (by omega),row]
      exact congrArg (fun y => (x z-y)^2) (centers j z)
    obtain ⟨bb,hbb,hscore,hlabel⟩ := h.best
    have best₂ := (fo.cells 2 (by decide)).trans ((wr 2 (by decide)).trans hscore)
    have best₅ := (fo.cells 5 (by decide)).trans ((wr 5 (by decide)).trans hlabel)
    have next₄ := (fo.cells 4 (by decide)).trans wr4
    obtain ⟨z,ez,zio,zi,zr,zscore,zlabel⟩ := chooseExec xs tape o
      ((oi _ (by decide) (by decide) (by decide) (by decide)).trans p0)
      ((oi _ (by decide) (by decide) (by decide) (by decide)).trans p2)
      ((oi _ (by decide) (by decide) (by decide) (by decide)).trans p4)
      ((oi _ (by decide) (by decide) (by decide) (by decide)).trans p5)
    have fit : RowFrame s z :=
      ⟨h.toRowFrame.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans
        ((runIO advanceOps v).trans (fo.toIO.trans zio))),fun q a₁ a₂ a₃ a₄ => zi ▸ oi q a₁ a₂ a₃ a₄,
        fun q hq => by
          have h₂ : q≠2 := by omega
          have h₅ : q≠5 := by omega
          rw [zr q h₂ h₅,fo.cells q (by omega),wr q (by omega),h.cells q hq]⟩
    refine ⟨z,?_,⟨fit,?_,?_,(zr 4 (by decide) (by decide)).trans next₄,?_⟩,?_⟩
    · exact (blockExec xs tape advanceOps v).seq (eo.seq ez)
    · rw [zi,fo.center,wc]; ring
    · rw [zi,fo.row,wx]
    · refine ⟨_,firstNext f j bb hbb,?_,?_⟩
      · rw [zscore,best₂,score']; split_ifs <;> rfl
      · rw [zlabel,best₂,score',best₅,next₄]; split_ifs <;> rfl
    · rw [zi,fo.ints _ (by decide) (by decide) (by decide)]
      simp [w,advanceOps,runBlock,Atom.act,v,setI,setR,write]
  obtain ⟨t,loop_,done_,_⟩ := MachineLoop.invariant xs tape iterate 477 (k-1) (8+distCost d+32)
    (fun i t => Inv s t d i f) one 0 (by omega) init initial cnt
  obtain ⟨b',first,_,label⟩ := done_.best
  rw [show k-1+1=k by omega] at first
  refine ⟨t,?_,done_.toRowFrame,done_.endRow,?_⟩
  · convert (blockExec xs tape startOps s).seq (eb.seq ((blockExec xs tape seedOps b).seq loop_)) using 1
    simp [startOps,seedOps,rowCost]; omega
  · rw [←firstNearest hk c x b' first]; exact label

end SeparatedGMM.MachineBasinNearest
