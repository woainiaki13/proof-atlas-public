import SeparatedGMM.MachineJacobiPlane

/-! Initialize a packed identity basis for every Jacobi training batch. -/
namespace SeparatedGMM.MachineJacobiIdentity
open Machine MachineInput MachineCompiler MachineOutput MachineSigns
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineJacobiPivot (width gap)
open MachineJacobiPlane (index address Stored)
open MachineJacobiStride (word)
open JacobiLoop

def setup : List Atom := [.mov 740 702,.mov 743 699,.mov 744 699,.inc 744,.num 745 0]
def writeDiag : List Atom := [.lit 743 1,.mov 745 700]
def writeOff : List Atom := [.lit 743 0,.dec 745]
def bump : List Atom := [.lit 744 0,.inc 743,.inc 743,.inc 744,.inc 744]
def test := Stmt.branch (.zero 745) (block writeDiag) (block writeOff)
def body := Stmt.seq test (block bump)
def code := Stmt.seq (block setup) (countdown 740 body)

structure At (s t : State) (n u i : ℕ) : Prop extends MachineBasinNearest.IO s t where
  stable : ∀ j, j<740 ∨ 745<j → t.ints j=s.ints j
  re : t.ints 743=u+2*i
  im : t.ints 744=u+2*i+1
  gap : t.ints 745=MachineJacobiPivot.gap n i
  values : ∀ q < i, word t (u+2*q)=if MachineJacobiPivot.gap n q=0 then 1 else 0
  cells : ∀ j,j<u ∨ u+2*i≤j → t.reals j=s.reals j

theorem execute {d l m} (xs : List Bool) (tape : Tape d l) (s : State) (u : ℕ)
    (dim : s.ints 700=width m) (base : s.ints 699=u) (sq : s.ints 702=width m*width m) :
    ∃ t c, Executes xs tape code s t c ∧ c≤96*(width m*width m)+48 ∧
      At s t (width m) u (width m*width m) ∧ Stored t u (1 : Mat m) := by
  let n := width m
  let a := runBlock setup s
  have init : At s a n u 0 := by
    refine ⟨MachineBasinNearest.runIO _ _,?_,?_,?_,rfl,fun q h => by omega,fun _ _ => rfl⟩
    · intro j hj;simp [a,setup,runBlock,Atom.act,setI,write,
        show j≠740 by omega,show j≠743 by omega,show j≠744 by omega,show j≠745 by omega]
    · simp [a,setup,runBlock,Atom.act,setI,write,base]
    · simp [a,setup,runBlock,Atom.act,setI,write,base]
  have iterate (i : ℕ) (_ : i<n*n) (v : State) (inv : At s v n u i) (_ : v.ints 740=n*n-i) :
      ∃ t c, Executes xs tape body (setI v 740 (n*n-(i+1))) t c ∧ c≤72 ∧
        At s t n u (i+1) ∧ t.ints 740=n*n-(i+1) := by
    let w := setI v 740 (n*n-(i+1))
    have wd : w.ints 700=n := by simpa [w,setI,write] using (inv.stable 700 (by omega)).trans dim
    have wr : w.ints 743=u+2*i := inv.re
    have wi : w.ints 744=u+2*i+1 := inv.im
    have wg : w.ints 745=gap n i := inv.gap
    have st (j : ℕ) (hj : j<740 ∨ 745<j) : w.ints j=s.ints j := by
      simpa [w,setI,write,show j≠740 by omega] using inv.stable j hj
    have t0 : ∃ z c,Executes xs tape test w z c ∧ c≤32 ∧ MachineBasinNearest.IO w z ∧
        (∀ j,j≠745 → z.ints j=w.ints j) ∧ z.ints 745=gap n (i+1) ∧
        z.reals (u+2*i)=(if gap n i=0 then 1 else 0) ∧ (∀ j,j≠u+2*i → z.reals j=w.reals j) := by
      by_cases zero : gap n i=0
      · have yes : w.ints 745=0 := wg.trans zero
        refine ⟨_,_,.yes (g:=.zero 745) yes (blockExec xs tape writeDiag w),by decide,MachineBasinNearest.runIO _ _,?_,?_,?_,?_⟩
        · intro j hj;simp [writeDiag,runBlock,Atom.act,setI,setR,write,hj]
        · simp [writeDiag,runBlock,Atom.act,setI,setR,write,gap,zero,wd]
        · simp [writeDiag,runBlock,Atom.act,setI,setR,write,wr,zero]
        · intro j hj;simp [writeDiag,runBlock,Atom.act,setI,setR,write,wr,hj]
      · have no : w.ints 745≠0 := fun e => zero (wg.symm.trans e)
        refine ⟨_,_,.no (g:=.zero 745) no (blockExec xs tape writeOff w),by decide,MachineBasinNearest.runIO _ _,?_,?_,?_,?_⟩
        · intro j hj;simp [writeOff,runBlock,Atom.act,setI,setR,write,hj]
        · simp [writeOff,runBlock,Atom.act,setI,setR,write,gap,zero,wg]
        · simp [writeOff,runBlock,Atom.act,setI,setR,write,wr,zero]
        · intro j hj;simp [writeOff,runBlock,Atom.act,setI,setR,write,wr,hj]
    obtain ⟨z,c,e,bc,io,iz,zg,cell,other⟩ := t0
    let t := runBlock bump z
    have zr : z.ints 743=u+2*i := (iz _ (by decide)).trans wr
    have zi : z.ints 744=u+2*i+1 := (iz _ (by decide)).trans wi
    have ct (j : ℕ) (ne : j≠u+2*i+1) : t.reals j=z.reals j := by simp [t,bump,runBlock,Atom.act,setI,setR,write,zi,ne]
    have same (j : ℕ) (h : j<u+2*i ∨ u+2*i+2≤j) : t.reals j=v.reals j :=
      (ct _ (by omega)).trans (other _ (by omega))
    refine ⟨t,_,e.seq (blockExec xs tape bump z),by change c+40≤72;omega,⟨inv.toIO.trans ((show MachineBasinNearest.IO v w from ⟨rfl,rfl,rfl,rfl⟩).trans
      (io.trans (MachineBasinNearest.runIO bump z))),?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro j hj
      simpa [t,bump,runBlock,Atom.act,setI,setR,write,show j≠743 by omega,show j≠744 by omega] using
        (iz j (by omega)).trans (st j hj)
    · simp [t,bump,runBlock,Atom.act,setI,setR,write,zr];omega
    · simp [t,bump,runBlock,Atom.act,setI,setR,write,zi];omega
    · simpa [t,bump,runBlock,Atom.act,setI,setR,write] using zg
    · intro k hk;by_cases eq : k=i
      · subst k
        have re := (ct (u+2*i) (by omega)).trans cell
        have im : t.reals (u+2*i+1)=0 := by simp [t,bump,runBlock,Atom.act,setI,setR,write,zi]
        by_cases g : gap n i=0 <;> simp [word,re,im,g] <;> rfl
      · rw [←inv.values k (by omega)]
        simp [word,same (u+2*k) (by omega),same (u+2*k+1) (by omega)]
    · intro j h;exact (same _ (by omega)).trans (inv.cells _ (by omega))
    · simpa [t,bump,runBlock,Atom.act,setI,setR,write,w] using iz 740 (by decide)
  obtain ⟨t,c,ex,b,h,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape body 740 (n*n) 72
    (fun i v => At s v n u i) iterate 0 (by omega) a init (by simpa [a,setup,runBlock,Atom.act,setI,write] using sq)
  refine ⟨t,_,(blockExec xs tape setup s).seq ex,?_,h,?_⟩
  · change 40+c≤96*(n*n)+48;simp at b;omega
  · intro i j
    have il : index i<n := (finSumFinEquiv i).isLt
    have jl : index j<n := (finSumFinEquiv j).isLt
    have bound : index i*n+index j<n*n := by
      calc _ < (index i+1)*n := by rw [Nat.add_mul,one_mul];omega
           _ ≤ _ := Nat.mul_le_mul_right _ il
    have dd : gap n (index i*n+index j)=0 ↔ i=j :=
      (MachineJacobiPivot.gap_diagonal (finSumFinEquiv i) (finSumFinEquiv j)).trans finSumFinEquiv.injective.eq_iff
    simpa [address,n,Matrix.one_apply,dd] using h.values (index i*n+index j) bound

end SeparatedGMM.MachineJacobiIdentity
