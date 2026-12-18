import SeparatedGMM.MachineTrainingRowsCell

/-! Serialize every physical training pair in order. A rejected observation
still receives its zero discriminant. The two separate real/imaginary arrays
contain precisely the present feature vectors expected by the Gram machine. -/
namespace SeparatedGMM.MachineTrainingRows
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineTrainingRowsPorts MachineTrainingRowsData
open MachineTrainingBatch MachineTensorNetwork PhysicalSplit
variable {D obs p r m H N k J : ℕ}

def body := Stmt.seq MachineTrainingRowsCell.code (.prim (.inc 1715) rfl)
def code := Stmt.seq (.prim (.iconst 1715 0) rfl) (.seq (.prim (.icopy 1716 1704) rfl) (countdown 1716 body))
def per (L : Arena p r m H N) := MachineTrainingRowsPorts.cost L N+MachineTrainingRowsCell.limit r m H+32
def cap (L : Arena p r m H N) := per L*N+24
def Kept (j : ℕ) := (j<20 ∨ 200≤j ∧ j<1740) ∧ j≠1715 ∧ j≠1716
def Outside (L : Arena p r m H N) (n j : ℕ) := (j<L.tags ∨ L.tags+n≤j) ∧
  (j<L.plus ∨ L.plus+n*(2*r)≤j) ∧ (j<L.minus ∨ L.minus+n*(2*r)≤j)

structure Prefix (s u : State) (L : Arena p r m H N) (n : ℕ) (rows : Fin N → TrainingViews.View r) : Prop where
  idx : u.ints 1715=n
  ints : ∀ j,Kept j → u.ints j=s.ints j
  tags : ∀ i : Fin N,i.val<n → u.reals (L.tags+i)=MachineGramCursor.flag (rows i)
  views : ∀ i : Fin N,i.val<n → payload u (vplus L i) (vminus L i) (rows i)
  mem : ∀ j,30≤j → Outside L n j → u.reals j=s.reals j
  samples : u.samples=s.samples
  coins : u.coins=s.coins
  out : u.outputRev=s.outputRev

private theorem mono {v} (e : MachineSchedule.Expr v) {a b : Fin v→ℕ} (h : ∀ j,a j≤b j) :
    e.eval a≤e.eval b := by
  induction e with
  | nat => exact le_rfl
  | var j => exact h j
  | plus _ _ ha hb => exact Nat.add_le_add ha hb
  | times _ _ ha hb => exact Nat.mul_le_mul ha hb

private theorem cost_le (L : Arena p r m H N) (i : ℕ) (h : i≤N) :
    MachineTrainingRowsPorts.cost L i≤MachineTrainingRowsPorts.cost L N := by
  apply Nat.add_le_add_right
  apply mono
  intro j; unfold vals; split <;> omega

set_option maxHeartbeats 1500000 in
theorem execute (xs : List Bool) (tape : Tape D obs) (s : State) (L : Arena p r m H N)
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (a : Fin (J+1))
    (rows : Fin N → PhysicalViews.Row k p r) (bank : Fixed L s) (data : Inputs s L screen Q base a rows) :
    let out := fun i => PhysicalGrid.atScale screen Q hd base a (rows i)
    ∃ t c,Executes xs tape code s t c ∧ c≤cap L ∧ Rows t L.tags L.plus L.minus out ∧
      (∀ j,Kept j → t.ints j=s.ints j) ∧ (∀ j,30≤j → Outside L N j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro out
  let z := setI s 1715 0
  let v := setI z 1716 N
  have Nreg : s.ints 1704=N := bank 4
  have ez : Executes xs tape (.prim (.iconst 1715 0) rfl) s z 8 := .prim rfl
  have ev : Executes xs tape (.prim (.icopy 1716 1704) rfl) z v 8 := by
    apply Executes.prim; simp [z,v,step,place,setI,write,Nreg]
  have init : Prefix s v L 0 out :=
    ⟨by simp [v,z,setI,write],fun j h => by simp [v,z,setI,write,h.2.1,h.2.2],by simp,by simp,fun _ _ _ => rfl,rfl,rfl,rfl⟩
  have loop (rem j : ℕ) (u : State) (ct : u.ints 1716=rem) (sz : j+rem=N) (iv : Prefix s u L j out) :
      ∃ t c,Executes xs tape (countdown 1716 body) u t c ∧ c≤per L*rem+8 ∧ Prefix s t L N out := by
    induction rem generalizing j u with
    | zero => exact ⟨u,8,.untilDone (g:=.zero _) ct,by simp,by simpa using sz ▸ iv⟩
    | succ rem ih =>
      let b := setI u 1716 rem
      let i : Fin N := ⟨j,by omega⟩
      have dec : Executes xs tape (.prim (.dec 1716) rfl) u b 8 := by
        apply Executes.prim; simp [b,step,place,setI,ct]
      have bank' : Fixed L b := by
        intro l
        have lt : 1700+l.val<1715 := by omega
        have keep : Kept (1700+l.val) := ⟨Or.inr ⟨by omega,by omega⟩,by omega,by omega⟩
        simpa [b,setI,write,keep.2.2] using (iv.ints _ keep).trans (bank l)
      have te := L.tagEnd
      have we := L.plusEnd
      have lo := L.gainLo.trans L.gainEnd.le
      have wp : L.plus≤L.minus := by omega
      have tp : L.tags≤L.plus := by omega
      have w (l : ℕ) : vplus L l=L.plus+l*(2*r) := by unfold vplus; rw [two_mul]
      have v' (l : ℕ) : vminus L l=L.minus+l*(2*r) := by unfold vminus; rw [two_mul]
      have bdata := data.carry (t:=b) (fun l hl ht => iv.mem l hl ⟨Or.inl ht,Or.inl (by omega),Or.inl (by omega)⟩)
      obtain ⟨t,c,et,bt,got⟩ := MachineTrainingRowsCell.execute xs tape b L screen Q hd base a rows i bank'
        (by simpa [b,setI,write,i] using iv.idx) bdata
      let u' := setI t 1715 (t.ints 1715+1)
      have inc : Executes xs tape (.prim (.inc 1715) rfl) t u' 8 := .prim rfl
      have cur : u'.ints 1716=rem := by simp [u',setI,write,got.keep 1716 (by decide),b]
      have frame (l : ℕ) (h : Kept l) : u'.ints l=s.ints l := by
        simp [u',b,setI,write,h.2.1,h.2.2,got.keep l h.1,iv.ints l h]
      have ends := rowEnd (a:=2*r) i
      have ix : (i:ℕ)=j := rfl
      rw [ix] at ends
      have update : Prefix s u' L (j+1) out := by
        refine ⟨?_,frame,?_,?_,?_,got.samples.trans iv.samples,got.coins.trans iv.coins,got.out.trans iv.out⟩
        · simp [u',b,setI,write,got.keep 1715 (by decide),iv.idx]
        · intro l hl; by_cases eq : l.val=j
          · have e : l=i := Fin.ext eq; subst l; exact got.flag
          · exact (got.mem _ (by omega) (by omega) (Or.inl (by rw [w]; omega)) (Or.inl (by rw [v']; omega))).trans
              (iv.tags l (by omega))
        · intro l hl; by_cases eq : l.val=j
          · have e : l=i := Fin.ext eq; subst l; exact got.row
          · have endL := Nat.mul_le_mul_right (2*r) (show l.val+1≤j by omega)
            rw [Nat.succ_mul] at endL
            apply payloadAt (s:=u)
            · intro y lt up; change t.reals y=u.reals y
              rw [w] at lt up
              exact got.mem _ (by omega) (by omega) (Or.inl (by rw [w,ix]; omega)) (Or.inl (by rw [v',ix]; omega))
            · intro y lt up; change t.reals y=u.reals y
              rw [v'] at lt up
              exact got.mem _ (by omega) (by omega) (Or.inr (by rw [w,ix]; omega)) (Or.inl (by rw [v',ix]; omega))
            · exact iv.views l (by omega)
        · intro l hl outside
          rcases outside with ⟨ft,fp,fm⟩
          rw [Nat.succ_mul] at fp fm
          apply (got.mem _ hl (by omega) (by rw [w,ix]; omega) (by rw [v',ix]; omega)).trans
          exact iv.mem _ hl ⟨by omega,by omega,by omega⟩
      obtain ⟨end_,ec,tail,bound,finish⟩ := ih (j+1) u' cur (by omega) update
      have ba := cost_le L j (by omega)
      change c≤MachineTrainingRowsPorts.cost L j+MachineTrainingRowsCell.limit r m H at bt
      have nz : ¬(Guard.zero 1716).holds u := by change u.ints 1716≠0; omega
      refine ⟨end_,_,.untilIter nz (dec.seq (et.seq inc)) tail,?_,finish⟩
      rw [Nat.mul_succ]; dsimp only [per] at *; omega
  obtain ⟨end_,c,ex,bnd,last_⟩ := loop N 0 v (by simp [v,setI,write]) (by omega) init
  refine ⟨end_,_,ez.seq (ev.seq ex),by dsimp [cap]; omega,⟨fun i => last_.tags i i.isLt,?_⟩,last_.ints,last_.mem,
    last_.samples,last_.coins,last_.out⟩
  intro i; simpa only [vplus,vminus,two_mul] using last_.views i i.isLt

end SeparatedGMM.MachineTrainingRows
