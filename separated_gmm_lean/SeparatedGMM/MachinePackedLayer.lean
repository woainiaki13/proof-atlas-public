import SeparatedGMM.MachineSelectedArray
import SeparatedGMM.MachineTensorSeed

/-! Width-guarded packing of one recursive coefficient layer. All output
cells are zeroed first. A rank overflow returns both zero width and a zero
coefficient slab, including the padding accessed by the downstream kernel. -/
noncomputable section
namespace SeparatedGMM.MachinePackedLayer
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorRow
  MachineWriteColumn MachinePackScan

def words (r K : ℕ) := K*size r K
def zroute : List Assignment := [.copy 64 47,.copy 65 36,.const 50 0]
def clear := Stmt.seq (assignments zroute) (.seq (.prim (.literal 50 0) rfl) MachineTensorSeed.zeroWords)
def croute : List Assignment := [.copy 70 45,.copy 71 49,.copy 72 48,.copy 73 32,.copy 84 33,.const 85 0,.const 86 0]
def code := Stmt.seq clear (.seq (assignments croute) (.seq MachineColumnCount.code
  (.branch (.zero 86) (.seq (.prim (.icopy 30 85) rfl) MachinePackScan.code) (.prim (.iconst 30 0) rfl))))
def cost (r h M n stride diag : ℕ) := 40*words r (M+1)+48+56+
  ((32*diag+88)*n+8)+(MachinePackScan.per r h (M+1) stride diag*n+32)
abbrev rank {r h} (L : List (Column r h)) (θ : ℝ) (M : ℕ) :=
  if (kept θ L).length≤M then (kept θ L).length else 0
def coeff {r h} (L : List (Column r h)) (θ : ℝ) (M : ℕ) (b : Fin (M+1)) (i : Fin r) (k : Fin (M+1)) : ℂ :=
  if (kept θ L).length≤M then if hk : b.val<(kept θ L).length then packWord ((kept θ L)[b]).2 i k else 0 else 0

def stored {r K} (s : State) (P : ℕ) (D : TensorProgram.Coeff r K K) :=
  ∀ (b : Fin K) (i : Fin r) (k : Fin K),cell s (slabPos P r K b) (i.val*K+k.val)=D b i k

theorem forZero {r K} (s : State) (P : ℕ) (zero : blank s P (words r K)) (b : Fin K) (i : Fin r) (k : Fin K) :
    cell s (slabPos P r K b) (i.val*K+k.val)=0 := by
  have lim := MachineTapeLayout.indexBound i k
  have bl := Nat.mul_le_mul_right (size r K) b.isLt
  rw [Nat.succ_mul] at bl
  unfold slabPos cell atCell
  unfold words at zero
  have bd : 2*(i.val*K+k.val)+1<size r K := by unfold size; omega
  rw [zero _ (by omega) (by omega),zero _ (by omega) (by omega)]; rfl

theorem execute {d n r h} (xs : List Bool) (tape : Tape d n) (L : List (Column r h)) (s : State)
    (A U P M stride diag : ℕ) (θ : ℝ) (shape : Shape s r h (M+1) stride) (cnt : s.ints 32=L.length)
    (ap : s.ints 45=A) (up : s.ints 46=U) (pp : s.ints 47=P) (di : s.ints 48=diag) (th : realReg s 49=θ)
    (hh : h≤M+1) (pd : 30≤P) (tlow : s.ints 49<P) (tl : 0<s.ints 49) (al : 0<A) (ul : 0<U)
    (aHigh : A+L.length*diag<P) (uHigh : U+2*L.length+(r*h)*stride+2≤P)
    (data_ : MachinePackScan.stored s A U stride diag L) (mem : s.ints 36=words r (M+1)) (maxR : s.ints 33=M) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost r h M L.length stride diag ∧
      t.ints 30=rank L θ M ∧ stored t P (coeff L θ M) ∧
      (∀ j,keepReg j → j≠30 → t.ints j=s.ints j) ∧
      (∀ j,j≠0 → j<P ∨ P+words r (M+1)≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s zroute
  let b := setR a 50 0
  have init : Executes xs tape (.prim (.literal 50 0) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,setR]
  have zi (j : ℕ) (hj : j<50) : b.ints j=s.ints j := by simp [b,setR,a,zroute,assigned,Assignment.act,setI,write,
    show j≠50 by omega,show j≠64 by omega,show j≠65 by omega]
  have br (j : ℕ) (h : j≠0) : b.reals j=s.reals j := by simp [b,setR,a,zroute,assigned,Assignment.act,setI,write,h]
  obtain ⟨c,clear_,zc,cr,ci,cs,cc,co⟩ := MachineTensorSeed.zeroExec xs tape (words r (M+1)) P b (by exact mem) (by exact pp)
  let u := assigned c croute
  have ci0 (j : ℕ) (hj : j<50) := (ci j (by omega) (by omega)).trans (zi j hj)
  have ui (j : ℕ) (hj : j<50) : u.ints j=s.ints j := by
    have ne (k : ℕ) (hk : 70≤k) : j≠k := by omega
    simp [u,croute,assigned,Assignment.act,setI,write,ne 70 (by decide),ne 71 (by decide),ne 72 (by decide),ne 73 (by decide),
      ne 84 (by decide),ne 85 (by decide),ne 86 (by decide),ci0 j hj]
  have ur (j : ℕ) (nz : j≠0) (out : j<P ∨ P+words r (M+1)≤j) : u.reals j=s.reals j := (cr _ out).trans (br j nz)
  have z0 : u.reals 0=0 := (cr _ (Or.inl (by omega))).trans (by simp [b,setR,a,zroute,assigned,Assignment.act,setI,write])
  have cz (j : ℕ) (lo : P≤j) (hi : j<P+words r (M+1)) : u.reals j=0 := zc j lo hi
  have uvars : u.ints 70=A ∧ u.ints 71=s.ints 49 ∧ u.ints 72=diag ∧ u.ints 73=L.length ∧ u.ints 84=M ∧ u.ints 85=0 ∧ u.ints 86=0 := by
    simp [u,croute,assigned,Assignment.act,setI,write,ci0 45 (by decide),ci0 49 (by decide),ci0 48 (by decide),
      ci0 32 (by decide),ci0 33 (by decide),ap,di,cnt,maxR]
  obtain ⟨p70,p71,p72,p73,p84,p85,p86⟩ := uvars
  obtain ⟨v,ck,count_,cl,n85,_,n86,vk,vd⟩ := MachineColumnCount.execute xs tape (L.map Prod.fst) u A diag θ p70 p72 (by simpa using p73)
    (by change u.reals (u.ints 71)=_; rw [p71,ur _ (by omega) (Or.inl tlow)]; exact th)
    (by intro i; have idx : i.val<L.length := by simpa using i.isLt
        have bound := Nat.mul_le_mul_right diag (Nat.le_of_lt idx)
        rw [ur _ (by omega) (Or.inl (by omega))]; simpa using data_.1 ⟨i,idx⟩)
  have countEq := MachineSelectedArray.counted L θ
  rw [countEq,p85,zero_add] at n85; rw [countEq,p84,p86] at n86
  simp only [List.length_map] at cl
  have vi (j : ℕ) (hj : j<50) : v.ints j=s.ints j := (vk j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (ui j hj)
  have vv (j : ℕ) (nz : j≠0) (out : j<P ∨ P+words r (M+1)≤j) := (congrFun vd.1 j).trans (ur j nz out)
  have zero : blank v P (words r (M+1)) := fun j lo hi=>(congrFun vd.1 j).trans (cz j lo hi)
  have prefix_ := (assignmentsExec xs tape zroute s).seq (init.seq clear_)
  have before := assignmentsExec xs tape croute c
  by_cases fit : (kept θ L).length≤M
  · have gate : (Guard.zero 86).holds v := by simpa [Guard.holds,not_lt.mpr fit] using n86
    let w := setI v 30 (v.ints 85)
    have cp : Executes xs tape (.prim (.icopy 30 85) rfl) v w 8 := .prim rfl
    have wi (j : ℕ) (hj : j<50) (ne : j≠30) : w.ints j=s.ints j := by simp [w,setI,write,ne,vi j hj]
    have shp : Shape w r h (M+1) stride := by cases shape; constructor <;> rw [wi _ (by decide) (by decide)] <;> assumption
    have arr : MachinePackScan.stored w A U stride diag L := by
      constructor
      · intro i; have lim := Nat.mul_le_mul_right diag (Nat.le_of_lt i.isLt)
        exact (vv _ (by omega) (Or.inl (by omega))).trans (data_.1 i)
      · intro i j k
        have id := MachineTapeLayout.indexBound j k
        have bound := Nat.mul_le_mul_right stride id
        rw [Nat.succ_mul] at bound
        unfold atCell; change (⟨v.reals _,v.reals _⟩:ℂ)=_
        rw [vv _ (by omega) (Or.inl (by omega)),vv _ (by omega) (Or.inl (by omega))]; exact data_.2 i j k
    have alloc := Nat.mul_le_mul_right (size r (M+1)) (show (kept θ L).length≤M+1 by omega)
    change (kept θ L).length*size r (M+1)≤words r (M+1) at alloc
    obtain ⟨t,ct,scan,cb,out,_,ti,tr,ts,tc,to_⟩ := MachinePackScan.execute xs tape L w A U P (M+1) stride diag θ shp
      ((wi _ (by decide) (by decide)).trans cnt) ((wi _ (by decide) (by decide)).trans ap)
      ((wi _ (by decide) (by decide)).trans up) ((wi _ (by decide) (by decide)).trans pp) ((wi _ (by decide) (by decide)).trans di)
      (by change w.reals (w.ints 49)=_; rw [wi _ (by decide) (by decide)]; exact (vv _ (by omega) (Or.inl tlow)).trans th) hh
      ((congrFun vd.1 0).trans z0) (by omega) (by rw [wi _ (by decide) (by decide)]; exact tlow) aHigh uHigh arr
      (fun j lo hi=>zero j lo (by omega))
    refine ⟨t,_,prefix_.seq (before.seq (count_.seq (.yes gate (cp.seq scan)))),?_,?_,?_,fun j hj ne=>(ti _ hj).trans (wi j hj.1 ne),
      fun j nz esc=>(tr j (by unfold slabPos; omega)).trans (vv j nz esc),ts.trans (vd.2.2.1.trans cs),
      tc.trans (vd.2.2.2.1.trans cc),to_.trans (vd.2.2.2.2.trans co)⟩
    · change 8*3+(8+(_))+(8*7+(ck+(8+(8+ct))))≤_; unfold cost; omega
    · rw [ti 30 (by decide)]; simp [w,setI,write,n85,rank,fit]
    · intro b i k
      by_cases hb : b.val<(kept θ L).length
      · simpa [coeff,fit,hb] using out ⟨b,hb⟩ i k
      · have bnd := Nat.mul_le_mul_right (size r (M+1)) (Nat.le_of_not_gt hb)
        have eq : cell t (slabPos P r (M+1) b) (i.val*(M+1)+k.val)=cell w (slabPos P r (M+1) b) (i.val*(M+1)+k.val) := by
          unfold cell atCell; rw [tr _ (Or.inr (by unfold slabPos; omega)),tr _ (Or.inr (by unfold slabPos; omega))]
        rw [eq]; simpa [coeff,fit,hb] using (forZero v P zero b i k)
  · have gate : ¬(Guard.zero 86).holds v := by simp [Guard.holds,n86,lt_of_not_ge fit]
    let t := setI v 30 0
    have drop : Executes xs tape (.prim (.iconst 30 0) rfl) v t 8 := .prim rfl
    refine ⟨t,_,prefix_.seq (before.seq (count_.seq (.no gate drop))),?_,by simp [t,setI,write,rank,fit],?_,
      fun j hj ne=>by simp [t,setI,write,ne,vi j hj.1],fun j nz esc=>vv j nz esc,vd.2.2.1.trans cs,vd.2.2.2.1.trans cc,vd.2.2.2.2.trans co⟩
    · change 8*3+(8+_)+(8*7+(ck+(8+8+8)))≤_; unfold cost; omega
    · intro b i k; simpa [coeff,fit] using forZero v P zero b i k

end SeparatedGMM.MachinePackedLayer
