import SeparatedGMM.MachinePublicNat
import SeparatedGMM.MachineAnnulusFloodSweep
import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.RankCost

/-! Compute the exact binomial rank budget with successive integral quotients. -/
namespace SeparatedGMM.MachineRankBinomial
open Machine MachineCompiler MachineInput MachineOutput MachineNatural
open MachineBasinNearest (Atom block runBlock blockExec)

def setup : List Atom := [.mov 814 1222,.num 815 0,.mov 816 1223,.num 819 1]
def bump : List Atom := [.inc 815,.inc 816]
def body := Stmt.seq (block bump) (.seq (mul 820 816 819 821 822)
  (.seq (MachinePublicNat.divide 820 815) (MachinePublicNat.copyI 819 827)))
def code := Stmt.seq (block setup) (countdown 814 body)
def value (D i : ℕ) := (D+i).choose i

theorem recurrence (D i : ℕ) : (D+i+1)*value D i=value D (i+1)*(i+1) := by
  simpa [value,Nat.add_assoc] using Nat.succ_mul_choose_eq (D+i) i

theorem mono (D : ℕ) : Monotone (value D) := by
  apply monotone_nat_of_le_succ; intro i
  simp only [value,←Nat.add_assoc,Nat.choose_succ_succ];omega

def stepCap (D l : ℕ) :=
  let F := value D l
  let A := (D+l)*F
  16+((40+32*F)*(D+l)+24)+((32*(l+A)+120)*(A+1)+64)+8

def cap (D l : ℕ) := 32+(stepCap D l+24)*l+8

structure At (s t : State) (D i : ℕ) : Prop where
  stable : ∀ j,j<814 ∨ 828<j → t.ints j=s.ints j
  data : SameData s t
  count : t.ints 815=i
  top : t.ints 816=D+i
  bin : t.ints 819=value D i

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) {D l : ℕ}
    (deg : s.ints 1222=l) (dim : s.ints 1223=D) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap D l ∧ At s t D l := by
  let a := runBlock setup s
  have init : At s a D 0 := by
    refine ⟨?_,.refl s,rfl,by simp [a,setup,runBlock,Atom.act,setI,write,dim],by simp [a,setup,runBlock,Atom.act,setI,write,value]⟩
    intro j h;simp [a,setup,runBlock,Atom.act,setI,write,show j≠814 by omega,show j≠815 by omega,
      show j≠816 by omega,show j≠819 by omega]
  have iterate (i : ℕ) (hi : i<l) (u : State) (h : At s u D i) (_ : u.ints 814=l-i) :
      ∃ t c, Executes xs tape body (setI u 814 (l-(i+1))) t c ∧ c≤stepCap D l ∧ At s t D (i+1) ∧ t.ints 814=l-(i+1) := by
    let v := setI u 814 (l-(i+1))
    let w := runBlock bump v
    have wi : w.ints 815=i+1 := by simp [w,v,bump,runBlock,Atom.act,setI,write,h.count]
    have wt : w.ints 816=D+i+1 := by simp [w,v,bump,runBlock,Atom.act,setI,write,h.top]
    have wb : w.ints 819=value D i := h.bin
    obtain ⟨b,eb,bv,bi,bd⟩ := mulExec xs tape 820 816 819 821 822 w
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [wt,wb] at eb bv
    have den : b.ints 815=i+1 := (bi _ (by decide) (by decide) (by decide)).trans wi
    obtain ⟨g,c,eg,gc,gq,_,gi,gd⟩ := MachinePublicNat.divExec xs tape 820 815 (by decide) b
    rw [den,bv] at gc gq
    let t := setI g 819 (g.ints 827)
    have et : Executes xs tape (MachinePublicNat.copyI 819 827) g t 8 := .prim rfl
    have keep (k : ℕ) (hk : k<819 ∨ 828<k) : t.ints k=w.ints k := by
      simpa [t,setI,write,show k≠819 by omega] using
        (gi k (by omega) (by omega) (by omega) (by omega)).trans (bi k (by omega) (by omega) (by omega))
    have vc : value D i≤value D l := mono D (by omega)
    have ac : (D+i+1)*value D i≤(D+l)*value D l := Nat.mul_le_mul (by omega) vc
    have mc := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 32 vc) 40) (show D+i+1≤D+l by omega)
    have dc := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (Nat.add_le_add hi ac)) 120)
      (Nat.add_le_add_right ac 1)
    simp only [Nat.succ_eq_add_one] at dc
    refine ⟨t,_,(blockExec xs tape bump v).seq (eb.seq (eg.seq et)),?_,⟨?_,h.data.trans (bd.trans gd),
      (keep _ (by decide)).trans wi,by simpa [Nat.add_assoc] using (keep 816 (by decide)).trans wt,?_⟩,?_⟩
    · change 16+(((40+32*value D i)*(D+i+1)+24)+(c+8))≤_
      dsimp only [stepCap];omega
    · intro k hk
      have kg := keep k (by omega)
      simpa [w,v,bump,runBlock,Atom.act,setI,write,show k≠814 by omega,show k≠815 by omega,show k≠816 by omega] using
        kg.trans (show w.ints k=s.ints k by
          simpa [w,v,bump,runBlock,Atom.act,setI,write,show k≠814 by omega,show k≠815 by omega,show k≠816 by omega] using h.stable k hk)
    · rw [recurrence,Nat.mul_div_cancel _ (by omega)] at gq
      simpa [t,setI,write] using gq
    · exact keep 814 (by decide)
  obtain ⟨t,c,ex,b,h,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape body 814 l (stepCap D l)
    (fun i v => At s v D i) iterate 0 (by omega) a init (by simpa [a,setup,runBlock,Atom.act,setI,write] using deg)
  refine ⟨t,_,(blockExec xs tape setup s).seq ex,?_,h⟩
  change 32+c≤_;unfold cap;simp at b;omega

end SeparatedGMM.MachineRankBinomial
