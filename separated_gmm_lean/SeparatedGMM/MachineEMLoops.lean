import SeparatedGMM.MachineEMKernel
import SeparatedGMM.MachineSamples

/-! Publicly bounded scalar array programs. Private pointer registers are even,
and each nested loop receives a distinct odd counter. The fault flag is sticky.
All numerical divisions and square roots have machine-level positivity guards. -/
namespace SeparatedGMM.MachineEMLoops
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

inductive Bound where | dim | comps | batch | precision | rounds deriving DecidableEq

def Bound.reg : Bound → ℕ
  | .dim => 0 | .comps => 1 | .batch => 171 | .precision => 172 | .rounds => 173

theorem Bound.small (b : Bound) : b.reg<180 := by cases b <;> decide
theorem Bound.notFlag (b : Bound) : b.reg≠10 := by cases b <;> decide

def ptr (v : ℕ) := 180+2*v
def counter (depth : ℕ) := 181+2*depth

inductive Op where
  | point (v addr : ℕ) | fromPublic (v b : ℕ) | move (v from_ : ℕ) | bump (v : ℕ)
  | literal (v : ℕ) (a : ℚ) | copy (v x : ℕ)
  | plus (v x y : ℕ) | minus (v x y : ℕ) | times (v x y : ℕ)
  | quotient (v x y : ℕ) | root (v x : ℕ) | requirePos (x : ℕ) | fail
  | sample (v : ℕ)
  | kernel

def zeroPtr := ptr 0

def fault : Stmt := .prim (.iconst 10 1) rfl

/-- Materializing zero directly before the comparison keeps fault containment
valid even for an aliased or malformed incoming real buffer. -/
def testPos (x : ℕ) (bad good : Stmt) : Stmt :=
  .seq (.prim (.literal zeroPtr 0) rfl) (.branch (.le (ptr x) zeroPtr) bad good)

/-- The radial primitive initializes its fixed pointer cells itself. Its only
data input is real cell 7. Negative radii signal failure; a squared radius is
always nonnegative. -/
def kernelPointers : Stmt :=
  .seq (.prim (.iconst (ptr 7) 7) rfl)
  (.seq (.prim (.iconst (ptr 8) 8) rfl)
  (.seq (.prim (.iconst (ptr 1) 1) rfl)
    (.prim (.literal (ptr 1) 1) rfl)))

def guardedKernel : Stmt :=
  .seq kernelPointers
    (.seq (.prim (.literal (ptr 8) 0) rfl)
      (.branch (.le (ptr 8) (ptr 7))
        (MachineEMKernel.kernel Bound.precision.reg (ptr 120) (ptr 8) (ptr 7) (ptr 1)) fault))

def Op.code : Op → Stmt
  | .point v a => .prim (.iconst (ptr v) a) rfl
  | .fromPublic v b => .prim (.icopy (ptr v) b) rfl
  | .move v a => .prim (.icopy (ptr v) (ptr a)) rfl
  | .bump v => .prim (.inc (ptr v)) rfl
  | .literal v q => .prim (.literal (ptr v) q) rfl
  | .copy v a => .prim (.copy (ptr v) (ptr a)) rfl
  | .plus v a b => .prim (.add (ptr v) (ptr a) (ptr b)) rfl
  | .minus v a b => .prim (.sub (ptr v) (ptr a) (ptr b)) rfl
  | .times v a b => .prim (.mul (ptr v) (ptr a) (ptr b)) rfl
  | .quotient v a b => testPos b (.seq fault (.prim (.literal (ptr v) 0) rfl))
      (.prim (.div (ptr v) (ptr a) (ptr b)) rfl)
  | .root v a => testPos a (.seq fault (.prim (.literal (ptr v) 0) rfl)) (.prim (.sqrt (ptr v) (ptr a)) rfl)
  | .requirePos a => testPos a fault .skip
  | .fail => fault
  | .sample v => .prim (.sample (ptr v)) rfl
  | .kernel => guardedKernel

def Op.reads : Op → ℕ | .sample _ => 1 | _ => 0

inductive Block where
  | skip
  | op (a : Op)
  | seq (a b : Block)
  | le (x y : ℕ) (yes no : Block)
  | bounded (b : Bound) (body : Block)

def Block.compile (depth : ℕ) : Block → Stmt
  | .skip => .skip
  | .op inst => inst.code
  | .seq a b => .seq (a.compile depth) (b.compile depth)
  | .le x y a b => .branch (.le (ptr x) (ptr y)) (a.compile depth) (b.compile depth)
  | .bounded b a => .seq (.prim (.icopy (counter depth) b.reg) rfl)
      (countdown (counter depth) (a.compile (depth+1)))

def Block.cost (d : ℕ) (N : Bound → ℕ) : Block → ℕ
  | .skip => 0
  | .op .kernel => 64*N .precision+128
  | .op _ => 48+4*d
  | .seq a b => a.cost d N+b.cost d N
  | .le _ _ a b => 16+max (a.cost d N) (b.cost d N)
  | .bounded b a => (a.cost d N+24)*N b+16

def Block.reads (N : Bound → ℕ) : Block → ℕ
  | .skip => 0 | .op inst => inst.reads | .seq a b => a.reads N+b.reads N
  | .le _ _ a b => max (a.reads N) (b.reads N)
  | .bounded b a => a.reads N*N b

def Block.minReads (N : Bound → ℕ) : Block → ℕ
  | .skip => 0 | .op inst => inst.reads | .seq a b => a.minReads N+b.minReads N
  | .le _ _ a b => min (a.minReads N) (b.minReads N)
  | .bounded b a => a.minReads N*N b

/-- Preservation of public scalar controls, the enclosing loop counters, the
coin and output streams, and a previously raised flag. -/
structure Frame (dep : ℕ) (s t : State) : Prop where
  low : ∀ j, j<180 → j≠10 → t.ints j=s.ints j
  outer : ∀ j, j<dep → t.ints (counter j)=s.ints (counter j)
  bad : s.ints 10≠0 → t.ints 10≠0
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

theorem Frame.refl (dep : ℕ) (s : State) : Frame dep s s := ⟨by simp,by simp,id,rfl,rfl,rfl⟩

theorem Frame.trans {dep s t u} (a : Frame dep s t) (b : Frame dep t u) : Frame dep s u :=
  ⟨fun j hj h => (b.low j hj h).trans (a.low j hj h),fun j hj => (b.outer j hj).trans (a.outer j hj),
   b.bad ∘ a.bad,b.coins.trans a.coins,b.inputPos.trans a.inputPos,b.output.trans a.output⟩

theorem Frame.weaken {dep s t} (a : Frame (dep+1) s t) : Frame dep s t :=
  { a with outer := fun j h => a.outer j (by omega) }

private theorem frameI (dep : ℕ) (s : State) (r val : ℕ)
    (hc : (∃ j, r=ptr j) ∨ r=counter dep ∨ (r=10 ∧ val≠0)) :
    Frame dep s (setI s r val) := by
  obtain ⟨j,rfl⟩ | rfl | ⟨rfl,h⟩ := hc
  all_goals
    constructor
    · intro j hj hne; simp [setI,write,ptr,counter, *] <;> omega
    · intro j hj; simp [setI,write,ptr,counter, *] <;> omega
    · simp +arith [setI,write,ptr,counter, *]
    all_goals rfl

private theorem frameR (dep : ℕ) (s : State) (r : ℕ) (v : ℝ) : Frame dep s (setR s r v) :=
  ⟨by simp [setR],by simp [setR],id,rfl,rfl,rfl⟩

/-- The same guarded program has an exact success value and a sticky sign
failure. Buffer aliases on entry are harmless because the three pointers are
established before arithmetic. -/
theorem kernelRun {d n} (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) :
    ∃ t c, Executes xs tape guardedKernel s t c ∧ c≤64*s.ints Bound.precision.reg+128 ∧
      (0≤s.reals 7 → t.reals 8=MachineEMKernel.value (s.ints Bound.precision.reg) (s.reals 7) ∧
        t.ints 10=s.ints 10) ∧ (s.reals 7<0 → t.ints 10=1) ∧ t.samples=s.samples ∧
      Frame dep s t ∧ (∀ j, j≠1 → j≠8 → t.reals j=s.reals j) ∧
      (∀ i, i≠ptr 7 → i≠ptr 8 → i≠ptr 1 → i≠ptr 120 → i≠10 → t.ints i=s.ints i) ∧
      t.ints (ptr 7)=7 ∧ t.ints (ptr 8)=8 ∧ t.ints (ptr 1)=1 := by
  let a := setI s (ptr 7) 7
  let b := setI a (ptr 8) 8
  let c := setI b (ptr 1) 1
  let e := setR c (ptr 1) 1
  let f := setR e (ptr 8) 0
  have pa : Executes xs tape (.prim (.iconst (ptr 7) 7) rfl) s a 8 := .prim rfl
  have pb : Executes xs tape (.prim (.iconst (ptr 8) 8) rfl) a b 8 := .prim rfl
  have pc : Executes xs tape (.prim (.iconst (ptr 1) 1) rfl) b c 8 := .prim rfl
  have pe : Executes xs tape (.prim (.literal (ptr 1) 1) rfl) c e 8 := by
    apply Executes.prim; simp [e,step,place,setR]
  have pf : Executes xs tape (.prim (.literal (ptr 8) 0) rfl) e f 8 := by
    apply Executes.prim; simp [f,step,place,setR]
  have fr := ((((frameI dep s (ptr 7) 7 (Or.inl ⟨_,rfl⟩)).trans
    (frameI dep a (ptr 8) 8 (Or.inl ⟨_,rfl⟩))).trans
    (frameI dep b (ptr 1) 1 (Or.inl ⟨_,rfl⟩))).trans
    (frameR dep c (ptr 1) 1)).trans (frameR dep e (ptr 8) 0)
  have val : realReg f (ptr 7)=s.reals 7 := by simp [realReg,f,e,c,b,a,setI,setR,write,ptr]
  have realF (j : ℕ) (h1 : j≠1) (h8 : j≠8) : f.reals j=s.reals j := by
    simp [f,e,c,b,a,setI,setR,write,ptr,h1,h8]
  have intF (i : ℕ) (h7 : i≠ptr 7) (h8 : i≠ptr 8) (h1 : i≠ptr 1) : f.ints i=s.ints i := by
    simp [f,e,c,b,a,setI,setR,write,h1,h8,h7]
  have zero : realReg f (ptr 8)=0 := by simp [realReg,f,e,c,b,a,setI,setR,write,ptr]
  have unit : realReg f (ptr 1)=1 := by simp [realReg,f,e,c,b,a,setI,setR,write,ptr]
  have first : Executes xs tape kernelPointers s e 32 := pa.seq (pb.seq (pc.seq pe))
  by_cases hu : 0≤s.reals 7
  · have test : (Guard.le (ptr 8) (ptr 7)).holds f := by change realReg f _≤realReg f _; rwa [zero,val]
    obtain ⟨t,ex,tv,ft,_⟩ := MachineEMKernel.kernelExec xs tape 172 (ptr 120) (ptr 8) (ptr 7)
      (ptr 1) f (s.ints Bound.precision.reg) (s.reals 7) rfl val hu unit (by decide)
      (by decide) (by decide) (by decide) (by change (7:ℕ)≠8; decide) (by change (1:ℕ)≠8; decide)
    have h8 : t.ints (ptr 8)=8 := (ft.ints _ (by decide)).trans rfl
    have flag_ : t.ints 10=s.ints 10 := (ft.ints _ (by decide)).trans rfl
    refine ⟨t,_,first.seq (pf.seq (.yes test ex)),by omega,
      fun _ => ⟨by simpa [realReg,h8] using tv,flag_⟩,fun neg => False.elim ((not_lt_of_ge hu) neg),ft.samples,?_,?_,?_,(ft.ints _ (by decide)).trans rfl,h8,
      (ft.ints _ (by decide)).trans rfl⟩
    · refine fr.trans ⟨?_,?_,fun h => by rwa [ft.ints 10 (by decide)],ft.coins,ft.inputPos,ft.output⟩
      · intro j hj _; exact ft.ints j (by unfold ptr; omega)
      · intro j _; exact ft.ints _ (by unfold ptr counter; omega)
    · intro j h1 h8'; exact (ft.reals _ (by change j≠8; exact h8')).trans (realF j h1 h8')
    · intro i h7 h8' h1 h120 _; exact (ft.ints i h120).trans (intF i h7 h8' h1)
  · have test : ¬(Guard.le (ptr 8) (ptr 7)).holds f := by change ¬realReg f _≤realReg f _; rwa [zero,val]
    have fail_ : Executes xs tape fault f (setI f 10 1) 8 := .prim rfl
    exact ⟨_,_,first.seq (pf.seq (.no test fail_)),by omega,fun pos => False.elim (hu pos),
      fun _ => by simp [setI,write],rfl,fr.trans (frameI dep f 10 1 (Or.inr (Or.inr ⟨rfl,by decide⟩))),
      realF,fun i h7 h8 h1 _ h10 => by simpa [setI,write,h10] using intF i h7 h8 h1,rfl,rfl,rfl⟩

private theorem execOp {d n} (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State)
    (op : Op) (N : Bound→ℕ) (prec : s.ints Bound.precision.reg=N .precision) (avail : s.samples+op.reads≤n) :
    ∃ t c, Executes xs tape op.code s t c ∧ c≤(Block.op op).cost d N ∧ t.samples=s.samples+op.reads ∧ Frame dep s t := by
  have byI (r v j : ℕ) (hr : r=ptr j) := frameI dep s r v (Or.inl ⟨j,hr⟩)
  have badF := frameI dep s 10 1 (Or.inr (Or.inr ⟨rfl,by decide⟩))
  cases op with
  | kernel =>
    obtain ⟨t,c,ex,bc,_,_,sm,fr,_,_⟩ := kernelRun xs tape dep s
    exact ⟨t,c,ex,by simpa [Block.cost,prec] using bc,sm,fr⟩
  | point a b => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,byI _ b a rfl⟩
  | fromPublic a b => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,byI _ (s.ints b) a rfl⟩
  | move a b => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,byI _ (s.ints (ptr b)) a rfl⟩
  | bump a => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,byI _ (s.ints (ptr a)+1) a rfl⟩
  | copy a b => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩
  | plus a b c => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩
  | minus a b c => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩
  | times a b c => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩
  | literal a q => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩
  | fail => exact ⟨_,8,.prim rfl,by simp [Block.cost]; omega,rfl,badF⟩
  | sample a =>
    have cap : s.samples<n := by change s.samples+1≤n at avail; omega
    exact ⟨_,_,MachineSamples.loadExec xs tape s _ cap,by simp [Block.cost],rfl,
      ⟨by simp [MachineSamples.load],by simp [MachineSamples.load],id,rfl,rfl,rfl⟩⟩
  | quotient v x y | root v y | requirePos y =>
    all_goals
      let a := setR s zeroPtr 0
      have lit : Executes xs tape (.prim (.literal zeroPtr 0) rfl) s a 8 := by
        apply Executes.prim; simp [step,place,setR,a]
      have az : realReg a zeroPtr=0 := by simp [a,setR,realReg,write]
      have ba := setI a 10 1
      have ff := frameI dep a 10 1 (Or.inr (Or.inr ⟨rfl,by decide⟩))
      have flag_ : Executes xs tape fault a (setI a 10 1) 8 := .prim rfl
      by_cases h : (Guard.le (ptr y) zeroPtr).holds a
    all_goals first
      | (have hzero : Executes xs tape (.prim (.literal (ptr v) 0) rfl) (setI a 10 1)
            (setR (setI a 10 1) (ptr v) 0) 8 := by apply Executes.prim; simp [step,place,setR]
         exact ⟨_,_,lit.seq (.yes h (flag_.seq hzero)),by simp [Block.cost]; omega,rfl,
           ((frameR dep s _ _).trans ff).trans (frameR dep _ _ _)⟩)
      | exact ⟨_,_,lit.seq (.yes h flag_),by simp [Block.cost]; omega,rfl,(frameR dep s _ _).trans ff⟩
      | skip
    all_goals
      have hy : 0<realReg a (ptr y) := by
        change ¬realReg a (ptr y)≤realReg a zeroPtr at h; rwa [az,not_le] at h
    all_goals first
      | exact ⟨_,_,lit.seq (.no h (MachineEMKernel.divExec xs tape a (ptr v) (ptr x) (ptr y) hy.ne')),
          by simp [Block.cost]; omega,rfl,(frameR dep s _ _).trans (frameR dep a _ _)⟩
      | (have ex : Executes xs tape (.prim (.sqrt (ptr v) (ptr y)) rfl) a
            (setR a (ptr v) (Real.sqrt (realReg a (ptr y)))) 8 := by
              apply Executes.prim
              simp [step,place,setR,realReg,show ¬a.reals (a.ints (ptr y))<0 from not_lt.mpr hy.le]
         exact ⟨_,_,lit.seq (.no h ex),by simp [Block.cost]; omega,rfl,(frameR dep s _ _).trans (frameR dep a _ _)⟩)
      | exact ⟨_,_,lit.seq (.no h (.skip a)),by simp [Block.cost]; omega,rfl,frameR dep s _ _⟩

/-- All histories terminate within the structural public bound, including
malformed numerical histories. Only a finite sample-tape capacity is required. -/
theorem boundedReadsExec {d n} (xs : List Bool) (tape : Tape d n) (b : Block) (dep : ℕ)
    (N : Bound → ℕ) (s : State) (schedule : ∀ i, s.ints i.reg=N i)
    (cap : s.samples+b.reads N≤n) :
    ∃ t c, Executes xs tape (b.compile dep) s t c ∧ c≤b.cost d N ∧
      t.samples≤s.samples+b.reads N ∧ Frame dep s t ∧ s.samples+b.minReads N≤t.samples := by
  induction b generalizing dep s with
  | skip => exact ⟨s,0,.skip s,le_rfl,by simp [Block.reads],Frame.refl ..,by simp [Block.minReads]⟩
  | op a =>
    obtain ⟨t,c,ex,bc,sm,fr⟩ := execOp xs tape dep s a N (schedule _) cap
    exact ⟨t,c,ex,bc,sm.le,fr,sm.ge⟩
  | seq a b ia ib =>
    change s.samples+(a.reads N+b.reads N)≤n at cap
    obtain ⟨u,c,hc,bc,sc,fc,lc⟩ := ia dep s schedule (by omega)
    obtain ⟨t,e,he,be,se,fe,le_⟩ := ib dep u
      (fun i => (fc.low _ i.small i.notFlag).trans (schedule i)) (by omega)
    exact ⟨t,c+e,hc.seq he,Nat.add_le_add bc be,by change _≤_+(_+_); omega,fc.trans fe,by change _+(_+_)≤_; omega⟩
  | le x y a b ia ib =>
    change s.samples+max (a.reads N) (b.reads N)≤n at cap
    by_cases test : (Guard.le (ptr x) (ptr y)).holds s
    · obtain ⟨t,c,ex,bc,sm,fr,lo⟩ := ia dep s schedule (by omega)
      exact ⟨t,_,.yes test ex,by change _≤16+max _ _; omega,by change _≤_+max _ _; omega,fr,by change _+min _ _≤_; omega⟩
    · obtain ⟨t,c,ex,bc,sm,fr,lo⟩ := ib dep s schedule (by omega)
      exact ⟨t,_,.no test ex,by change _≤16+max _ _; omega,by change _≤_+max _ _; omega,fr,by change _+min _ _≤_; omega⟩
  | bounded b a ih =>
    let ctr := counter dep
    have loop (m : ℕ) (u : State) (ct : u.ints ctr=m) (su : ∀ j, u.ints j.reg=N j)
        (hc : u.samples+a.reads N*m≤n) :
        ∃ t c, Executes xs tape (countdown ctr (a.compile (dep+1))) u t c ∧
          c≤(a.cost d N+24)*m+8 ∧ t.samples≤u.samples+a.reads N*m ∧ Frame dep u t ∧ u.samples+a.minReads N*m≤t.samples := by
      induction m generalizing u with
      | zero => exact ⟨u,8,.untilDone (g:=.zero ctr) ct,by omega,by simp,Frame.refl ..,by simp⟩
      | succ m im =>
        let v := setI u ctr m
        have fv := frameI dep u ctr m (Or.inr (Or.inl rfl))
        have dec_ : Executes xs tape (.prim (.dec ctr) rfl) u v 8 := by
          apply Executes.prim; simp [step,place,v,setI,ct]
        have sv (j : Bound) := (fv.low _ j.small j.notFlag).trans (su j)
        rw [Nat.mul_succ] at hc
        obtain ⟨w,c,ex,bc,sc,fw,lw⟩ := ih (dep+1) v sv (by change u.samples+_≤_; omega)
        have wc : w.ints ctr=m := (fw.outer dep (by omega)).trans (by simp [v,setI,write,ctr])
        have ws : w.samples≤u.samples+a.reads N := sc
        obtain ⟨t,e,ek,be,se,ft,lt_⟩ := im w wc
          (fun j => (fw.low _ j.small j.notFlag).trans (sv j)) (by omega)
        change u.samples+a.minReads N≤w.samples at lw
        have nz : ¬(Guard.zero ctr).holds u := by change u.ints ctr≠0; omega
        exact ⟨t,_,.untilIter nz (dec_.seq ex) ek,by rw [Nat.mul_succ]; omega,
          by rw [Nat.mul_succ]; omega,(fv.trans fw.weaken).trans ft,by rw [Nat.mul_succ]; omega⟩
    let u := setI s ctr (N b)
    have set_ : Executes xs tape (.prim (.icopy ctr b.reg) rfl) s u 8 := by
      change Executes _ _ _ _ (setI s ctr (N b)) _; rw [←schedule b]; exact .prim rfl
    have fu := frameI dep s ctr (N b) (Or.inr (Or.inl rfl))
    obtain ⟨t,c,ex,bc,sc,fr,lo⟩ := loop (N b) u (by simp [u,setI,write])
      (fun j => (fu.low _ j.small j.notFlag).trans (schedule j)) cap
    exact ⟨t,_,set_.seq ex,by change _≤(_+24)*_+16; omega,sc,fu.trans fr,lo⟩

theorem boundedExec {d n} (xs : List Bool) (tape : Tape d n) (b : Block) (dep : ℕ)
    (N : Bound → ℕ) (s : State) (schedule : ∀ i, s.ints i.reg=N i)
    (cap : s.samples+b.reads N≤n) :
    ∃ t c, Executes xs tape (b.compile dep) s t c ∧ c≤b.cost d N ∧
      t.samples≤s.samples+b.reads N ∧ Frame dep s t := by
  obtain ⟨t,c,ex,bc,sc,fr,_⟩ := boundedReadsExec xs tape b dep N s schedule cap
  exact ⟨t,c,ex,bc,sc,fr⟩

end SeparatedGMM.MachineEMLoops
