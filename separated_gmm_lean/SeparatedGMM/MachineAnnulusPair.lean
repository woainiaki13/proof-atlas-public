import SeparatedGMM.MachineAnnulusWitness

/-! The uniform compiled witness reader. All counts, the doubled radius and
the decision flag are created by code; only the public factor, distances and
node membership are read from the caller's arrays. -/
namespace SeparatedGMM.MachineAnnulusPair
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness

def addresses : List Assignment := [.const 343 3,.const 344 0,.const 345 1,.const 346 2,
  .const 350 4,.const 354 6,.const 355 7]

def start := Stmt.seq (assignments addresses) (.seq (.prim (.literal 350 0) rfl)
  (.seq (.prim (.copy 344 350) rfl) (.seq (.prim (.copy 345 350) rfl)
  (.seq (.prim (.copy 346 350) rfl) (.prim (.add 343 342 342) rfl)))))

def pair := Stmt.seq start (.seq scan MachineAnnulusWitness.finish)

structure Locations (s : State) : Prop where
  row : 8≤s.ints 340
  mask : 8≤s.ints 341
  radius : 8≤s.ints 342
  x : 8≤s.ints 351
  y : 8≤s.ints 352
  factor : 8≤s.ints 353

/-- Writing the scratch pointers, zero counts, zero scalar and doubled radius. -/
private theorem startExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (h : Locations s) :
    ∃ u, Executes xs tape start s u 96 ∧ Layout u ∧ FinishLayout u ∧
      u.reals 0=0 ∧ u.reals 1=0 ∧ u.reals 2=0 ∧ u.reals 4=0 ∧
      realReg u 343=2*realReg s 342 ∧
      (∀ j, j∉([343,344,345,346,350,354,355]:List ℕ) → u.ints j=s.ints j) ∧
      (∀ j, 8≤j → u.reals j=s.reals j) ∧ MachineAnnulusScan.IO s u := by
  let a := assigned s addresses
  let b := setR a 350 0
  let c := setR b 344 (realReg b 350)
  let e := setR c 345 (realReg c 350)
  let f := setR e 346 (realReg e 350)
  let u := setR f 343 (realReg f 342+realReg f 342)
  have ha := assignmentsExec xs tape addresses s
  have hb : Executes xs tape (.prim (.literal 350 0) rfl) a b 8 := by
    apply Executes.prim; simp [b,setR,place,Machine.step]
  have hc : Executes xs tape (.prim (.copy 344 350) rfl) b c 8 := .prim rfl
  have he : Executes xs tape (.prim (.copy 345 350) rfl) c e 8 := .prim rfl
  have hf : Executes xs tape (.prim (.copy 346 350) rfl) e f 8 := .prim rfl
  have hu : Executes xs tape (.prim (.add 343 342 342) rfl) f u 8 := .prim rfl
  have hi (j : ℕ) (hj : j∉([343,344,345,346,350,354,355]:List ℕ)) : u.ints j=s.ints j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    obtain ⟨p,q,r,ss,t,v,w⟩ := hj
    simp [u,f,e,c,b,a,setR,addresses,assigned,Assignment.act,setI,write,p,q,r,ss,t,v,w]
  have hkeep (j : ℕ) (hj : 8≤j) : u.reals j=s.reals j := by
    change write (write (write (write (write s.reals 4 _) 0 _) 1 _) 2 _) 3 _ j=_
    simp [write,show j≠4 by omega,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]
  have hr := h.radius
  have l : Layout u := ⟨(h.row.trans' (by decide : 3≤8)), (h.mask.trans' (by decide : 3≤8)),
    (h.radius.trans' (by decide : 3≤8)),by change 3≤3; decide,rfl,rfl,rfl⟩
  have fl : FinishLayout u := ⟨h.radius,h.x,h.y,h.factor,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u,ha.seq (hb.seq (hc.seq (he.seq (hf.seq hu)))),l,fl,?_,?_,?_,?_,?_,hi,hkeep,⟨rfl,rfl,rfl,rfl⟩⟩
  all_goals change _ = _
  all_goals simp [u,f,e,c,b,a,setR,realReg,addresses,assigned,Assignment.act,setI,write,
    show s.ints 342≠4 by omega,show s.ints 342≠0 by omega,show s.ints 342≠1 by omega,
    show s.ints 342≠2 by omega,two_mul]

structure PairFrame (s t : State) (m : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  bit : t.ints 349≤1
  row : t.ints 340=s.ints 340+m
  mask : t.ints 341=s.ints 341+m
  upper : ∀ j, 355<j → t.ints j=s.ints j
  lower : ∀ j, j<340 → t.ints j=s.ints j
  inputPtrs : ∀ j, j∈([342,351,352,353]:List ℕ) → t.ints j=s.ints j
  memory : ∀ j, 8≤j → t.reals j=s.reals j

theorem pairExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (x y : Fin m) (h : Locations s)
    (count : s.ints 347=m) (row : ∀ i : Fin m, s.reals (s.ints 340+i)=D x i)
    (member : ∀ i : Fin m, s.reals (s.ints 341+i)=mask U i)
    (radius : realReg s 342=D x y) (xx : realReg s 351=mask U x) (yy : realReg s 352=mask U y)
    (factor : realReg s 353=3*(w:ℝ)) :
    ∃ t fuel, Executes xs tape pair s t fuel ∧ fuel≤80*m+232 ∧
      (t.ints 349=1 ↔ witness D w U x y) ∧ PairFrame s t m := by
  obtain ⟨u,setup,lu,fu,z0,z1,z2,z4,dd,ui,ur,uo⟩ := startExec xs tape s h
  have ct := (ui 347 (by decide)).trans count
  obtain ⟨b,run,fr,_,cnt,nr,lr⟩ := scanExec xs tape m u lu ct
  have bp (j : ℕ) (hp : j∉([340,341,347]:List ℕ)) : b.ints j=u.ints j := by
    simp at hp; exact fr.ints j hp.1 hp.2.1 hp.2.2
  have bf : FinishLayout b := by
    obtain ⟨a,c,e,f,g,i,j,k,l,p⟩ := fu
    constructor <;> (rw [bp _ (by decide)]; assumption)
  have keep (j : ℕ) (hj : 8≤j) := (fr.memory j (by omega)).trans (ur j hj)
  have base (r : ℕ) (hr : r∈([342,351,352,353]:List ℕ)) :
      b.ints r=s.ints r := by
    simp at hr
    rcases hr with hr|hr|hr|hr <;> subst r <;> exact (bp _ (by decide)).trans (ui _ (by decide))
  have v (r : ℕ) (hr : r∈([342,351,352,353]:List ℕ)) (big : 8≤s.ints r) : realReg b r=realReg s r := by
    simp [realReg,base r hr,keep _ big]
  have ut (i : Fin m) : term u i=mask U i := by
    have lim := h.mask
    simp [term,ui 341 (by decide),ur _ (by omega : 8≤s.ints 341+i),member]
  have xrow (i : Fin m) : u.reals (u.ints 340+i)=D x i := by
    have lim := h.row
    simp [ui 340 (by decide),ur _ (by omega : 8≤s.ints 340+i),row]
  have rad : realReg u 342=D x y := by
    simpa [realReg,ui 342 (by decide),ur _ h.radius] using radius
  have bm : b.reals 0=U.card := by simpa [z0,ut,maskSum] using cnt
  have inside : b.reals 1=(U.filter (fun i=>D x i≤D x y)).card := by
    simpa [z1,ball,xrow,rad,ut,filterSum] using nr
  have large : b.reals 2=(U.filter (fun i=>D x i≤2*D x y)).card := by
    simpa [z2,ball,xrow,dd,radius,ut,filterSum] using lr
  obtain ⟨t,c,finish_,cap,ok,ti,tr,fo,lim⟩ := finishExec xs tape b D w U x y bf
    ((v _ (by decide) h.radius).trans radius) ((v _ (by decide) h.x).trans xx)
    ((v _ (by decide) h.y).trans yy) ((v _ (by decide) h.factor).trans factor)
    ((fr.memory 4 (by decide)).trans z4) bm inside large
  have up (j : ℕ) (above : 355<j ∨ j<340) : t.ints j=s.ints j := by
    rw [ti j (by omega),fr.ints j (by omega) (by omega) (by omega)]
    apply ui; simp; omega
  refine ⟨t,96+(80*m+8+c),setup.seq (run.seq finish_),by omega,ok,⟨(uo.trans fr.toIO).trans fo,lim,?_,?_,
    fun j hi=>up j (Or.inl hi),fun j lo=>up j (Or.inr lo),?_,?_⟩⟩
  · rw [ti _ (by decide),fr.row,ui _ (by decide)]
  · rw [ti _ (by decide),fr.mask,ui _ (by decide)]
  · intro j hj; rw [ti j (by simp at hj; omega),base j hj]
  · intro j hj; exact (tr j (by omega) (by omega)).trans (keep j hj)

end SeparatedGMM.MachineAnnulusPair
