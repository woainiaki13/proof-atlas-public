import SeparatedGMM.MachineAffineGram

/-! Rectangular coordinate frame and zero origin written to ordinary real cells.
This is both the rank-deficient fallback and the full-dimensional reference. -/
namespace SeparatedGMM.MachineAffineGramIdentity
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch

def zeroCell := Stmt.seq (.prim (.literal 272 0) rfl) (.prim (.inc 272) rfl)
def zeroVector := Stmt.seq (.prim (.icopy 274 240) rfl) (countdown 274 zeroCell)
def zeroCost (D : ℕ) := 40*D+16

structure ZeroFrame (s t : State) (base D : ℕ) : Prop where
  regs : ∀ j, j≠272 → j≠274 → t.ints j=s.ints j
  data_ : ∀ j, (j<base ∨ base+D≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem zeroExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State)
    (base : ℕ) (wp : s.ints 272=base) (dim : s.ints 240=D) :
    ∃ t, Executes xs tape zeroVector s t (zeroCost D) ∧ inVec t base (0 : Point D) ∧
      t.ints 272=base+D ∧ ZeroFrame s t base D := by
  let a := setI s 274 D
  have set_ : Executes xs tape (.prim (.icopy 274 240) rfl) s a 8 := by unfold a; rw [←dim]; exact .prim rfl
  let I (i : ℕ) (q : State) := q.ints 272=base+i ∧
    (∀ j < i, q.reals (base+j)=0) ∧ ZeroFrame s q base i
  have init : I 0 a := ⟨by simp [a,setI,write,wp],by simp,⟨fun j _ ne=>by simp [a,setI,write,ne],
    fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  have iteration (i : ℕ) (_ : i<D) (u : State) (inv : I i u) (_ : u.ints 274=D-i) :
      ∃ t, Executes xs tape zeroCell (setI u 274 (D-(i+1))) t 16 ∧ I (i+1) t ∧ t.ints 274=D-(i+1) := by
    let q := setI u 274 (D-(i+1))
    let w := setR q 272 0
    let t := setI w 272 (w.ints 272+1)
    have zero : Executes xs tape (.prim (.literal 272 0) rfl) q w 8 := by apply Executes.prim; simp [step,place,w,setR]
    have inc_ : Executes xs tape (.prim (.inc 272) rfl) w t 8 := .prim rfl
    obtain ⟨pu,past,fr⟩ := inv
    have ptr : q.ints 272=base+i := by simp [q,setI,write,pu]
    refine ⟨t,zero.seq inc_,⟨?_,?_,⟨?_,?_,fr.samples,fr.coins,fr.output⟩⟩,?_⟩
    · simp [t,w,setI,setR,write,ptr,Nat.add_assoc]
    · intro j hj
      by_cases cur : j=i
      · simp [t,w,setI,setR,write,ptr,cur]
      · simp [t,w,setI,setR,write,q,pu,cur,past j (by omega)]
    · intro j h2 h4
      simp [t,w,q,setI,setR,write,h2,h4,fr.regs j h2 h4]
    · intro j sep_
      simp [t,w,q,setR,setI,write,pu,show j≠base+i by omega,fr.data_ j (by omega)]
    · simp [t,w,q,setR,setI,write]
  obtain ⟨t,ht,ptrAnd,_⟩ := MachineLoop.invariant xs tape zeroCell 274 D 16 I iteration 0
    (Nat.zero_le _) a init (by simp [a,setI,write])
  obtain ⟨ptr,past,fr⟩ := ptrAnd
  refine ⟨t,?_,fun j=>past _ j.isLt,ptr,fr⟩
  convert set_.seq ht using 1
  change 40*D+16=8+((16+24)*(D-0)+8); simp; omega

def basisRow := Stmt.seq zeroVector (.seq (.prim (.literal 273 1) rfl)
  (.seq (MachineNatural.add 273 240 267) (.prim (.inc 273) rfl)))
def setup : List Assignment := [.copy 272 263,.copy 273 263,.copy 266 258]
def identity := Stmt.seq (assignments setup) (countdown 266 basisRow)
def identityCost (D p : ℕ) := (72*D+72)*p+32

structure Frame (s t : State) (base D p : ℕ) : Prop where
  regs : ∀ j, j≠266 → j≠267 → j≠272 → j≠273 → j≠274 → t.ints j=s.ints j
  data_ : ∀ j, (j<base ∨ base+p*D≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private structure Prefix {D p : ℕ} (start : State) (h : p≤D) (base i : ℕ) (s : State) : Prop where
  ptr : s.ints 272=base+i*D
  diagonal : s.ints 273=base+i*D+i
  coords : ∀ row : Fin p, row.val < i → inVec s (base+row.val*D) (AffineFit.fallback h row)
  frame : Frame start s base D i

theorem identityExec {d n D p} (xs : List Bool) (tape : Tape d n) (s : State) (h : p≤D) (base : ℕ)
    (dim : s.ints 240=D) (width : s.ints 258=p) (wp : s.ints 263=base) :
    ∃ t, Executes xs tape identity s t (identityCost D p) ∧
      (∀ i : Fin p, inVec t (base+i.val*D) (AffineFit.fallback h i)) ∧ Frame s t base D p := by
  let a := assigned s setup
  have init : Prefix s h base 0 a := ⟨by simpa [a,setup,assigned,Assignment.act,setI,write] using wp,
    by simpa [a,setup,assigned,Assignment.act,setI,write] using wp,fun _ not_=>by omega,
    ⟨fun j n1 n2 n3 n4 n5=>by simp [a,setup,assigned,Assignment.act,setI,write,n1,n3,n4],
      fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  have each (i : ℕ) (hi : i<p) (u : State) (inv : Prefix s h base i u) (_ : u.ints 266=p-i) :
      ∃ t, Executes xs tape basisRow (setI u 266 (p-(i+1))) t (72*D+48) ∧
        Prefix s h base (i+1) t ∧ t.ints 266=p-(i+1) := by
    let q := setI u 266 (p-(i+1))
    have qi (j : ℕ) (ne : j≠266) : q.ints j=u.ints j := by simp [q,setI,write,ne]
    have read (j : ℕ) (n1 : j≠266) (n2 : j≠267) (n3 : j≠272) (n4 : j≠273) (n5 : j≠274) :=
      ((qi j n1).trans (inv.frame.regs j n1 n2 n3 n4 n5))
    have dd := (read 240 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
    obtain ⟨v,ev,z,ve,fv⟩ := zeroExec xs tape q (base+i*D) ((qi _ (by decide)).trans inv.ptr) dd
    have diag := (fv.regs 273 (by decide) (by decide)).trans ((qi 273 (by decide)).trans inv.diagonal)
    let w := setR v 273 1
    have ew : Executes xs tape (.prim (.literal 273 1) rfl) v w 8 := by apply Executes.prim; simp [step,place,w,setR]
    have wd : w.ints 240=D := (fv.regs 240 (by decide) (by decide)).trans dd
    obtain ⟨b,eb,wp',bi,bd⟩ := MachineNatural.addExec xs tape 273 240 267 w (by decide)
    let t := setI b 273 (b.ints 273+1)
    have et : Executes xs tape (.prim (.inc 273) rfl) b t 8 := .prim rfl
    have keepI (j : ℕ) (n1 : j≠267) (n2 : j≠273) : t.ints j=v.ints j :=
      (show t.ints j=b.ints j by simp [t,setI,write,n2]).trans (bi j n1 n2)
    have bank : t.reals=write v.reals (base+i*D+i) 1 := by
      change b.reals=_
      rw [bd.1]; simp [w,setR,diag]
    have guard : i<D := hi.trans_le h
    refine ⟨t,?_,⟨?_,?_,?_,⟨?_,?_,bd.2.2.1.trans (fv.samples.trans inv.frame.samples),
      bd.2.2.2.1.trans (fv.coins.trans inv.frame.coins),bd.2.2.2.2.trans (fv.output.trans inv.frame.output)⟩⟩,?_⟩
    · convert ev.seq (ew.seq (eb.seq et)) using 1; unfold zeroCost; rw [wd]; omega
    · rw [keepI _ (by decide) (by decide),ve,Nat.add_mul]; ring
    · change write b.ints 273 (b.ints 273+1) 273=_
      simp [write,wp',wd,show w.ints 273=v.ints 273 by rfl,diag,Nat.add_mul]; omega
    · intro row hrow col
      rw [bank]
      by_cases ei : row.val=i
      · have test : col=row.castLE h ↔ col.val=row.val := Fin.ext_iff
        have value := z col
        change v.reals (base+i*D+col.val)=0 at value
        simp [write,AffineFit.fallback,test,ei,value]
      · have rm := Nat.mul_le_mul_right D (show row.val+1 ≤ i by omega)
        rw [Nat.add_mul,one_mul] at rm
        have prev : base+row.val*D+col.val<base+i*D := by have := col.isLt; omega
        simp [write,show base+row.val*D+col.val≠base+i*D+i by omega,
          fv.data_ _ (Or.inl prev)]
        exact inv.coords row (by omega) col
    · intro j n1 n2 n3 n4 n5; exact (keepI j n2 n4).trans ((fv.regs j n3 n5).trans (read j n1 n2 n3 n4 n5))
    · intro j om
      simp only [Nat.add_mul,one_mul] at om
      rw [bank]
      simp only [write,if_neg (show j≠base+i*D+i by omega),fv.data_ j (by omega)]
      exact inv.frame.data_ j (by omega)
    · rw [keepI _ (by decide) (by decide),fv.regs _ (by decide) (by decide)]; simp [q,setI,write]
  obtain ⟨t,ht,fr,_⟩ := MachineLoop.invariant xs tape basisRow 266 p (72*D+48) (Prefix s h base)
    each 0 (Nat.zero_le _) a init (by change s.ints 258=p-0; simpa using width)
  refine ⟨t,?_,fun i=>fr.coords i i.isLt,fr.frame⟩
  convert (assignmentsExec xs tape setup s).seq ht using 1
  change (72*D+72)*p+32=8*3+((72*D+48+24)*(p-0)+8); simp; ring

/-- The low-dimensional reference consists of zero origin and the coordinate
basis. Address register 259 points to the origin; 263 points to the frame. -/
def fullReference := Stmt.seq (.prim (.icopy 272 259) rfl) (.seq zeroVector identity)
def referenceCost (D p : ℕ) := 8+(zeroCost D + identityCost D p)

theorem fullReferenceExec {d n k} (xs : List Bool) (tape : Tape d n) (s : State)
    (A sv R : ℕ) (hk : 0<k) (hd : 0<d) (full : d≤k)
    (hist : History d (AffineFit.historySize A k d sv R)) (orig base : ℕ)
    (dim : s.ints 240=d) (width : s.ints 258=min d k) (zptr : s.ints 259=orig) (mat : s.ints 263=base)
    (safe : apart orig d base ((min d k)*d)) :
    ∃ t, Executes xs tape fullReference s t (referenceCost d (min d k)) ∧
      inVec t orig (AffineFit.reference A k d sv R hk hd hist).1 ∧
      (∀ i : Fin (min d k), inVec t (base+i.val*d) ((AffineFit.reference A k d sv R hk hd hist).2 i)) ∧
      (∀ j, (j<orig ∨ orig+d≤j) → (j<base ∨ base+min d k*d≤j) → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := setI s 272 (s.ints 259)
  have ea : Executes xs tape (.prim (.icopy 272 259) rfl) s a 8 := .prim rfl
  obtain ⟨b,eb,bz,_,bf⟩ := zeroExec xs tape a orig (by simpa [a,setI,write] using zptr) dim
  obtain ⟨t,et,vals,fr⟩ := identityExec xs tape b (Nat.min_le_left d k) base
    ((bf.regs 240 (by decide) (by decide)).trans dim)
    ((bf.regs 258 (by decide) (by decide)).trans width)
    ((bf.regs 263 (by decide) (by decide)).trans mat)
  refine ⟨t,ea.seq (eb.seq et),?_,?_,fun j om om'=>(fr.data_ j om').trans (bf.data_ j om),
    fr.samples.trans bf.samples,fr.coins.trans bf.coins,fr.output.trans bf.output⟩
  · intro i
    unfold apart at safe
    rw [fr.data_ _ (by have := i.isLt; omega)]
    simpa only [AffineFit.reference,if_pos full] using bz i
  · simpa only [AffineFit.reference,if_pos full] using vals

end SeparatedGMM.MachineAffineGramIdentity
