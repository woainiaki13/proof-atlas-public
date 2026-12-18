import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.MachineAnnulusFloodSweep
import SeparatedGMM.JacobiLoop

/-! A row-major pivot scan over an interleaved real/imaginary matrix buffer.
The comparator uses the squared modulus, gives diagonals score -1, and replaces
the saved index only for a strictly larger score. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiPivot
open Machine MachineCompiler MachineInput MachineOutput MachineSigns
open MachineBasinNearest (Atom block runBlock blockExec runIO)
abbrev IO := MachineBasinNearest.IO

/-- Registers 705,706 point at the current real/imaginary pair. Register 704
counts the remaining off-diagonal entries before the next diagonal. -/
def diagOps : List Atom := [.lit 708 (-1),.mov 704 700]
def offOps : List Atom := [.mul 708 705 705,.mul 709 706 706,.add 708 708 709,.dec 704]
def scoreCode := Stmt.branch (.zero 704) (block diagOps) (block offOps)
def improve : List Atom := [.copy 710 708,.mov 711 707]
def choose := Stmt.branch (.le 708 710) .skip (block improve)
def advance : List Atom := [.inc 705,.inc 705,.inc 706,.inc 706,.inc 707]
def body := Stmt.seq scoreCode (.seq choose (block advance))
def setup : List Atom := [.num 704 0,.mov 705 701,.mov 706 701,.inc 706,.num 707 0,
  .num 708 0,.num 709 1,.num 710 2,.lit 710 (-2),.num 711 0,.mov 703 702]
def code := Stmt.seq (block setup) (countdown 703 body)

def gap (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if gap n j=0 then n else gap n j-1

def readScore (n : ℕ) (A : ℕ → ℂ) (j : ℕ) : ℝ := if gap n j=0 then -1 else Complex.normSq (A j)

/-- A sentinel strictly below the minimum score allows the first comparison
to select the initial entry even when it is diagonal. -/
def best (score : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0,-2)
  | j+1 => let b := best score j
           if score j ≤ b.2 then b else (j,score j)

structure Frame (s t : State) : Prop extends IO s t where
  ints : ∀ j, j<703 ∨ 711<j → t.ints j=s.ints j
  cells : ∀ j, 3≤j → t.reals j=s.reals j

structure At (s t : State) (n base i : ℕ) (A : ℕ → ℂ) : Prop extends Frame s t where
  dim : t.ints 700=n
  left : t.ints 705=base+2*i
  right : t.ints 706=base+2*i+1
  index : t.ints 707=i
  distance : t.ints 704=gap n i
  p0 : t.ints 708=0
  p1 : t.ints 709=1
  p2 : t.ints 710=2
  winner : t.ints 711=(best (readScore n A) i).1
  val : t.reals 2=(best (readScore n A) i).2

private theorem scoreExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (x : ℂ)
    (lo : 3≤s.ints 705) (hi : 3≤s.ints 706) (p0 : s.ints 708=0) (p1 : s.ints 709=1)
    (re : s.reals (s.ints 705)=x.re) (im : s.reals (s.ints 706)=x.im) :
    ∃ t c, Executes xs tape scoreCode s t c ∧ c≤48 ∧ IO s t ∧
      (∀ j, j≠704 → t.ints j=s.ints j) ∧ (∀ j,2≤j → t.reals j=s.reals j) ∧
      t.ints 704=(if s.ints 704=0 then s.ints 700 else s.ints 704-1) ∧
      t.reals 0=(if s.ints 704=0 then -1 else Complex.normSq x) := by
  by_cases di : s.ints 704=0
  · let t := runBlock diagOps s
    refine ⟨t,_,.yes (g:=.zero 704) di (blockExec xs tape diagOps s),by decide,runIO _ _,?_,?_,?_,?_⟩
    · intro j hj; simp [t,runBlock,diagOps,Atom.act,setR,setI,write,hj]
    · intro j hj; simp [t,runBlock,diagOps,Atom.act,setR,setI,write,p0,show j≠0 by omega]
    · simp [t,runBlock,diagOps,Atom.act,setR,setI,write,di]
    · simp [t,runBlock,diagOps,Atom.act,setR,setI,write,p0,di]
  · let t := runBlock offOps s
    refine ⟨t,_,.no (g:=.zero 704) di (blockExec xs tape offOps s),by decide,runIO _ _,?_,?_,?_,?_⟩
    · intro j hj; simp [t,runBlock,offOps,Atom.act,setR,setI,write,hj]
    · intro j hj; simp [t,runBlock,offOps,Atom.act,setR,setI,write,p0,p1,show j≠0 by omega,show j≠1 by omega]
    · simp [t,runBlock,offOps,Atom.act,setR,setI,write,di]
    · simp [t,runBlock,offOps,Atom.act,setR,setI,write,realReg,p0,p1,re,im,di,Complex.normSq_apply,
        show s.ints 706≠0 by omega]

private theorem chooseExec {d l} (xs : List Bool) (tape : Tape d l) (s : State)
    (p0 : s.ints 708=0) (p2 : s.ints 710=2) :
    ∃ t c, Executes xs tape choose s t c ∧ c≤32 ∧ IO s t ∧
      (∀ j, j≠711 → t.ints j=s.ints j) ∧ (∀ j,j≠2 → t.reals j=s.reals j) ∧
      t.ints 711=(if s.reals 0≤s.reals 2 then s.ints 711 else s.ints 707) ∧
      t.reals 2=(if s.reals 0≤s.reals 2 then s.reals 2 else s.reals 0) := by
  by_cases eq : s.reals 0 ≤ s.reals 2
  · have guard : (Guard.le 708 710).holds s := by simpa [Guard.holds,p0,p2] using eq
    exact ⟨s,8,.yes guard (.skip _),by decide,MachineBasinNearest.IO.refl s,fun _ _ => rfl,
      fun _ _ => rfl,by simp [eq],by simp [eq]⟩
  · have guard : ¬(Guard.le 708 710).holds s := by simpa [Guard.holds,p0,p2] using eq
    refine ⟨_,_,.no guard (blockExec xs tape improve s),by decide,runIO _ _,?_,?_,?_,?_⟩
    · intro j hj; simp [improve,runBlock,Atom.act,setR,setI,write,hj]
    · intro j hj; simp [improve,runBlock,Atom.act,setR,setI,write,hj,p2]
    · simp [improve,runBlock,Atom.act,setR,setI,write,eq]
    · simp [improve,runBlock,Atom.act,setR,setI,write,eq,p0,p2,realReg]

theorem scanExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (n base N : ℕ)
    (A : ℕ → ℂ) (dim : s.ints 700=n) (basePtr : s.ints 701=base) (count : s.ints 702=N)
    (lo : 3≤base) (re : ∀ i<N,s.reals (base+2*i)=(A i).re)
    (im : ∀ i<N,s.reals (base+2*i+1)=(A i).im) :
    ∃ t c, Executes xs tape code s t c ∧ c≤144*N+96 ∧ At s t n base N A := by
  let a := runBlock setup s
  have defs : At s a n base 0 A := by
    refine ⟨⟨runIO _ _,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      simp [a,setup,runBlock,Atom.act,setI,setR,write,show ∀ z,703≤z→z≤711→j≠z by omega]
    · intro j hj; simp [a,setup,runBlock,Atom.act,setI,setR,write,show j≠2 by omega]
    all_goals simp [a,setup,runBlock,Atom.act,setI,setR,write,best,gap,dim,basePtr]
  have init : a.ints 703=N-0 := by simp [a,setup,runBlock,Atom.act,setI,setR,write,count]
  have step (i : ℕ) (il : i<N) (u : State) (hu : At s u n base i A) (ct : u.ints 703=N-i) :
      ∃ t c, Executes xs tape body (setI u 703 (N-(i+1))) t c ∧ c≤120 ∧ At s t n base (i+1) A ∧
        t.ints 703=N-(i+1) := by
    let v := setI u 703 (N-(i+1))
    have vi (j : ℕ) (hj : j≠703) : v.ints j=u.ints j := by simp [v,setI,write,hj]
    have vl := (vi 705 (by decide)).trans hu.left
    have vr := (vi 706 (by decide)).trans hu.right
    obtain ⟨b,cb,eb,bb,ob,bi,br,bg,bv⟩ := scoreExec xs tape v (A i) (by rw [vl];omega) (by rw [vr];omega)
      ((vi _ (by decide)).trans hu.p0) ((vi _ (by decide)).trans hu.p1)
      (by rw [vl]; exact (hu.cells _ (by omega)).trans (re i il))
      (by rw [vr]; exact (hu.cells _ (by omega)).trans (im i il))
    have ui (j : ℕ) (h : j≠703) (g : j≠704) := (bi j g).trans (vi j h)
    obtain ⟨w,cw,ew,bw,ow,wi,wr,wb,wv⟩ := chooseExec xs tape b ((ui _ (by decide) (by decide)).trans hu.p0)
      ((ui _ (by decide) (by decide)).trans hu.p2)
    have pre (j : ℕ) (h : j≠703) (g : j≠704) (a : j≠711) := (wi j a).trans (ui j h g)
    let t := runBlock advance w
    have ti (j : ℕ) (o : j≠705) (e : j≠706) (ix : j≠707) : t.ints j=w.ints j := by
      simp [t,advance,runBlock,Atom.act,setI,write,o,e,ix]
    have sq : b.reals 0=readScore n A i := by rw [bv,vi 704 (by decide),hu.distance]; rfl
    have prev := (br 2 (by decide)).trans hu.val
    have win : (best (readScore n A) (i+1)).1=w.ints 711 := by
      rw [wb,sq,prev,ui 711 (by decide) (by decide),ui 707 (by decide) (by decide),hu.winner,hu.index]
      simp only [best]; split_ifs <;> rfl
    have value : (best (readScore n A) (i+1)).2=w.reals 2 := by
      rw [wv,sq,prev]; simp only [best]; split_ifs <;> rfl
    refine ⟨t,_,eb.seq (ew.seq (blockExec xs tape advance w)),by change cb+(cw+40)≤120; omega,
      ⟨⟨hu.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (ob.trans (ow.trans (runIO _ _)))),
        ?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro j hj; exact (ti j (by omega) (by omega) (by omega)).trans ((pre j (by omega) (by omega) (by omega)).trans (hu.ints j hj))
    · intro j hj; exact (wr j (by omega)).trans ((br j (by omega)).trans (hu.cells j hj))
    · exact (ti _ (by decide) (by decide) (by decide)).trans ((pre _ (by decide) (by decide) (by decide)).trans hu.dim)
    · simp +arith [t,advance,runBlock,Atom.act,setI,write,pre 705 (by decide) (by decide) (by decide),hu.left]
    · simp +arith [t,advance,runBlock,Atom.act,setI,write,pre 706 (by decide) (by decide) (by decide),hu.right]
    · simp [t,advance,runBlock,Atom.act,setI,write,pre 707 (by decide) (by decide) (by decide),hu.index]
    · rw [ti _ (by decide) (by decide) (by decide),wi _ (by decide),bg,vi 704 (by decide),vi 700 (by decide),hu.distance,hu.dim,gap]
    · exact (ti _ (by decide) (by decide) (by decide)).trans ((pre _ (by decide) (by decide) (by decide)).trans hu.p0)
    · exact (ti _ (by decide) (by decide) (by decide)).trans ((pre _ (by decide) (by decide) (by decide)).trans hu.p1)
    · exact (ti _ (by decide) (by decide) (by decide)).trans ((pre _ (by decide) (by decide) (by decide)).trans hu.p2)
    · exact (ti _ (by decide) (by decide) (by decide)).trans win.symm
    · exact value.symm
    · rw [ti _ (by decide) (by decide) (by decide),wi _ (by decide),bi _ (by decide)]; simp [v,setI,write]
  obtain ⟨t,c,ex,bound,h,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape _ 703 N 120
    (fun i u => At s u n base i A) step 0 (by omega) a defs init
  exact ⟨t,_,(blockExec xs tape setup s).seq ex,by change 88+c≤_;omega,h⟩

end SeparatedGMM.MachineJacobiPivot
