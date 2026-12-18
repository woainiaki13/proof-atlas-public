import SeparatedGMM.MachineWriteColumn
import SeparatedGMM.MachineScoreGrid

/-! Traverse all Jacobi columns in increasing order, packing exactly those
whose real diagonal exceeds the threshold; ties are discarded. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachinePackScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineNatural MachineTensorRow
open MachineWriteColumn

def choose := Stmt.branch (.le 45 49) .skip MachineWriteColumn.code
def move := Stmt.seq (MachineNatural.add 45 48 39) (.seq (inc 46) (inc 46))
def body := Stmt.seq choose move
def code := countdown 32 body
def per (r h K span diag : ℕ) := MachineWriteColumn.cost r h K span+72+32*diag

abbrev Column (r h : ℕ) := ℝ × (Fin r → Fin h → ℂ)
def kept {r h} (θ : ℝ) (l : List (Column r h)) := l.filter (fun x=>decide (θ<x.1))
def size (r K : ℕ) := 2*(r*K)
def slabPos (P r K b : ℕ) := P+b*size r K
def stored {r h} (s : State) (A U stride diag : ℕ) (l : List (Column r h)) :=
  (∀ i : Fin l.length,s.reals (A+i*diag)=l[i].1) ∧
  (∀ (i : Fin l.length) (j : Fin r) (k : Fin h),atCell s (U+2*i+(j.val*h+k.val)*stride)=l[i].2 j k)
def packWord {r h} (v : Fin r → Fin h → ℂ) (j : Fin r) (k : ℕ) := if hk : k<h then conj (v j ⟨k,hk⟩) else 0
def packed {r h} (s : State) (P K : ℕ) (l : List (Column r h)) := ∀ (b : Fin l.length) (i : Fin r) (k : Fin K),
    cell s (slabPos P r K b) (i.val*K+k.val)=packWord l[b].2 i k
def blank (s : State) (P words : ℕ) := ∀ j,P≤j → j<P+words → s.reals j=0
abbrev keepReg (j : ℕ) := j<50 ∧ j≠32 ∧ j≠39 ∧ j≠45 ∧ j≠46 ∧ j≠47

theorem execute {d n r h} (xs : List Bool) (tape : Tape d n) (l : List (Column r h)) (s : State) (A U P K stride diag : ℕ) (θ : ℝ)
    (shape : Shape s r h K stride) (cnt : s.ints 32=l.length) (ap : s.ints 45=A) (up : s.ints 46=U)
    (pp : s.ints 47=P) (di : s.ints 48=diag) (th : realReg s 49=θ) (hh : h≤K) (z : s.reals 0=0)
    (pd : 0<P) (tlow : s.ints 49<P) (aHigh : A+l.length*diag<P) (uHigh : U+2*l.length+(r*h)*stride+2≤P)
    (arr : stored s A U stride diag l) (zeros : blank s P ((kept θ l).length*size r K)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤per r h K stride diag*l.length+8 ∧ packed t P K (kept θ l) ∧
      t.ints 47=slabPos P r K (kept θ l).length ∧
      (∀ j, keepReg j → t.ints j=s.ints j) ∧
      (∀ j,j<P ∨ slabPos P r K (kept θ l).length≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  classical
  induction l generalizing s A U P with
  | nil=>exact ⟨s,8,.untilDone (s:=s) (g:=.zero 32) cnt,by simp,fun b=>Fin.elim0 b,by simpa [kept,slabPos] using pp,
      fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | cons a l ih=>
    let b := setI s 32 l.length
    have bi (j : ℕ) (hj : j≠32) : b.ints j=s.ints j := by simp [b,setI,write,hj]
    have dec_ : Executes xs tape (.prim (.dec 32) rfl) s b 8 := by apply Executes.prim; simp [Machine.step,place,b,setI,cnt]
    have test : (Guard.le 45 49).holds b ↔ a.1≤θ := by
      change b.reals (b.ints 45)≤b.reals (b.ints 49) ↔ _
      rw [bi _ (by decide),bi _ (by decide),ap,←th]
      have first := arr.1 ⟨0,by simp⟩
      simpa [b,setI,realReg] using (congrArg (fun u : ℝ=>u≤realReg s 49) (by simpa using first)).to_iff
    let used := if θ<a.1 then 1 else 0
    let next := P+used*size r K
    have small (i : Fin r) (k : Fin h) : U+(i.val*h+k.val)*stride+1<P := by
      have idx := MachineTapeLayout.indexBound i k
      have bound := Nat.mul_le_mul_right stride idx
      rw [Nat.succ_mul] at bound; omega
    have picked : ∃ v c, Executes xs tape choose b v c ∧ c≤MachineWriteColumn.cost r h K stride+16 ∧
        v.ints 47=next ∧ (∀ j,j<50 → j≠47 → v.ints j=b.ints j) ∧ (∀ j,j<P ∨ next≤j → v.reals j=s.reals j) ∧
        (θ<a.1 → ∀ (i : Fin r) (k : Fin K),cell v P (i.val*K+k.val)=packWord a.2 i k) ∧
        v.samples=s.samples ∧ v.coins=s.coins ∧ v.outputRev=s.outputRev := by
      by_cases hit : θ<a.1
      · have sb : Shape b r h K stride := by cases shape; constructor <;> rw [bi _ (by decide)] <;> assumption
        obtain ⟨v,run,ptr,sl,vi,vr,vs,vc,vo⟩ := MachineWriteColumn.execute xs tape b r h K U P stride sb
          ((bi _ (by decide)).trans up) ((bi _ (by decide)).trans pp) hh pd z small
        refine ⟨v,_,.no (test.not.mpr hit.not_ge) run,by omega,by simpa [next,used,hit,size] using ptr,vi,
          fun j out=>vr _ (by simpa [next,used,hit,size] using out),?_,vs,vc,vo⟩
        intro _ i k
        rw [sl]; by_cases act : k.val<h
        · have col := arr.2 ⟨0,by simp⟩ i ⟨k,act⟩
          simp only [if_pos act,packWord,dif_pos act]
          exact congrArg conj (by simpa [b,setI] using col)
        · simp only [if_neg act,packWord,dif_neg act]
          have left : size r K≤(kept θ (a::l)).length*size r K := by
            simp [kept,hit,Nat.succ_mul,size]
          have lim := MachineTapeLayout.indexBound i k
          change 2*(r*K)≤(kept θ (a::l)).length*size r K at left
          unfold cell atCell; rw [show b.reals=s.reals from rfl,zeros _ (by omega) (by omega),zeros _ (by omega) (by omega)]; rfl
      · exact ⟨b,_,.yes (test.mpr (le_of_not_gt hit)) (.skip _),by omega,by simpa [next,used,hit] using (bi 47 (by decide)).trans pp,
          fun _ _ _=>rfl,fun _ _=>rfl,fun h=>False.elim (hit h),rfl,rfl,rfl⟩
    obtain ⟨v,budget,hv,vc,vp,vi,vr,selected,vs,vcoins,vo⟩ := picked
    have vk (j : ℕ) (hj : j<50) (n32 : j≠32) (n47 : j≠47) := (vi j hj n47).trans (bi j n32)
    obtain ⟨a1,ha,a45,a1i,ad⟩ := MachineNatural.addExec xs tape 45 48 39 v (by decide)
    have stepD := (vk 48 (by decide) (by decide) (by decide)).trans di
    rw [stepD] at ha a45; rw [vk 45 (by decide) (by decide) (by decide),ap] at a45
    let a2 := setI a1 46 (a1.ints 46+1)
    let u := setI a2 46 (a2.ints 46+1)
    have h2 : Executes xs tape (inc 46) a1 a2 8 := .prim rfl
    have h3 : Executes xs tape (inc 46) a2 u 8 := .prim rfl
    have uk (j : ℕ) (hj : keepReg j) : u.ints j=s.ints j := by
      obtain ⟨lim,n32,n39,n45,n46,n47⟩ := hj
      simp [u,a2,setI,write,n46,a1i j n39 n45,vk j lim n32 n47]
    have ur (j : ℕ) (outside : j<P ∨ next≤j) : u.reals j=s.reals j := (congrFun ad.1 j).trans (vr j outside)
    have b46 : u.ints 46=U+2 := by simp [u,a2,setI,write,a1i 46 (by decide) (by decide),vk 46 (by decide) (by decide) (by decide),up]
    have n45 : u.ints 45=A+diag := by simpa [u,a2,setI,write] using a45
    have n47 : u.ints 47=next := by simpa [u,a2,setI,write,a1i 47 (by decide) (by decide)] using vp
    have u32 : u.ints 32=l.length := by simp [u,a2,setI,write,a1i 32 (by decide) (by decide),vi 32 (by decide) (by decide),b]
    have nShape : Shape u r h K stride := by cases shape; constructor <;> rw [uk _ (by decide)] <;> assumption
    have pLe : P≤next := Nat.le_add_right ..
    have countEq : (kept θ (a::l)).length=used+(kept θ l).length := by by_cases hit : θ<a.1 <;> simp [kept,used,hit,Nat.add_comm]
    have finalEq : slabPos next r K (kept θ l).length=slabPos P r K (kept θ (a::l)).length := by
      simp [slabPos,countEq,next,Nat.add_mul,Nat.add_assoc]
    have tailStore : stored u (A+diag) (U+2) stride diag l := by
      constructor
      · intro i; have lim := Nat.mul_le_mul_right diag (show i.val+1≤(a::l).length by simp)
        rw [Nat.succ_mul] at lim
        rw [ur _ (Or.inl (by omega))]; simpa +arith [Nat.add_mul] using arr.1 i.succ
      · intro i j k
        have ij := MachineTapeLayout.indexBound j k
        have lim := Nat.mul_le_mul_right stride ij
        rw [Nat.succ_mul] at lim
        unfold atCell; rw [ur _ (Or.inl (by simp only [List.length_cons] at uHigh; omega)),ur _ (Or.inl (by simp only [List.length_cons] at uHigh; omega))]
        simpa +arith [atCell] using arr.2 i.succ j k
    have blanks : blank u next ((kept θ l).length*size r K) := by
      intro j lo hi
      rw [ur _ (Or.inr lo)]; exact zeros j (by omega) (by change j<slabPos next r K _ at hi; rwa [finalEq] at hi)
    have highA : A+diag+l.length*diag<next := by simp only [List.length_cons,Nat.succ_mul] at aHigh; omega
    have highU : U+2+2*l.length+(r*h)*stride+2≤next := by simp only [List.length_cons,Nat.mul_succ] at uHigh; omega
    obtain ⟨t,b2,tail,cb,packedT,ptrT,ti,tr,ts,tc,to_⟩ := ih u (A+diag) (U+2) next nShape u32 n45 b46 n47
      ((uk _ (by decide)).trans di) (by change u.reals (u.ints 49)=_; rw [uk 49 (by decide),ur _ (Or.inl tlow)]; exact th)
      ((ur 0 (Or.inl pd)).trans z) (by omega) (by rw [uk 49 (by decide)]; omega) highA highU tailStore blanks
    have nz : ¬(Guard.zero 32).holds s := by change s.ints 32≠0; simp [cnt]
    have afterNext : next≤slabPos P r K (kept θ (a::l)).length := by rw [←finalEq]; exact Nat.le_add_right ..
    refine ⟨t,_,Executes.untilIter nz (dec_.seq (hv.seq (ha.seq (h2.seq h3)))) tail,?_,?_,ptrT.trans finalEq,
      fun j hj=>(ti j hj).trans (uk j hj),fun j outside=>(tr j (by rw [finalEq]; omega)).trans (ur j (by omega)),
      ts.trans (ad.2.2.1.trans vs),tc.trans (ad.2.2.2.1.trans vcoins),to_.trans (ad.2.2.2.2.trans vo)⟩
    · rw [List.length_cons,Nat.mul_succ]; unfold per at *; omega
    · by_cases hit : θ<a.1
      · have keq : kept θ (a::l)=a::kept θ l := by simp [kept,hit]
        have nextPos : next=P+size r K := by simp [next,used,hit]
        rw [keq]
        intro b i k
        refine Fin.cases ?_ (fun p=>?_) b
        · have lim := MachineTapeLayout.indexBound i k
          simp only [Fin.val_zero,slabPos,zero_mul,Nat.add_zero,List.getElem_cons_zero]
          have in1 : P+2*(i.val*K+k.val)+1<next := by rw [nextPos]; unfold size; omega
          unfold cell atCell
          rw [tr _ (Or.inl (by omega)),tr _ (Or.inl in1),show u.reals=v.reals from ad.1]
          exact selected hit i k
        · have old := packedT p i k
          have sp : slabPos P r K p.succ=slabPos next r K p := by simp [slabPos,nextPos,Nat.add_mul]; omega
          change cell t (slabPos P r K p.succ) _ = packWord (kept θ l)[p].2 i k
          rw [sp]; exact old
      · have eq : kept θ (a::l)=kept θ l := by simp [kept,hit]
        simpa [eq, next,used,hit] using packedT

end SeparatedGMM.MachinePackScan
