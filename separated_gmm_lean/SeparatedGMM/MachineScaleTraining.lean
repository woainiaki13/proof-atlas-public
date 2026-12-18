import SeparatedGMM.MachineScaleArena
import SeparatedGMM.MachineScaleCursor
import SeparatedGMM.MachineTrainingStage
import SeparatedGMM.MachineBasinRegisters

/-! A full phase/scale training program. Every iteration physically materializes
its views and appends its computed coefficient slab to permanent storage. -/
noncomputable section
namespace SeparatedGMM.MachineScaleTraining
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineTrainingRowsPorts MachineTrainingRowsData
open MachineScaleControl MachineTrainingStage RecursiveTraining TensorPacked MachineTensorNetwork MachineTrainingBatch
variable {d obs p r m H N n k J : ℕ}

abbrev code := MachineScaleControl.code

def bodyCap {L : Arena p r m H N} {z : Layout} (c : Schedule) (b : Banks L z n (c.width+1)) :=
  (Finset.univ.sup fun i : Fin n => MachineTrainingRows.cap (b.atLevel i) )+
  ((Finset.range n).sup fun j => (Finset.range (c.width+2)).sup fun h => cap z r h j N c.width c.sweeps)+
  nextCost p r N (MachinePackedLayer.words r (c.width+1))

def cost {L : Arena p r m H N} {z : Layout} (c : Schedule) (b : Banks L z n (c.width+1)) :=
  startCost p r N+(bodyCap c b+24)*n+8

structure Frame (s t : Machine.State) (L : Arena p r m H N) (z : Layout) (n K : ℕ) : Prop where
  reg : ∀ a, Persistent a → t.ints a=s.ints a
  real : ∀ a, Protected L z n K a → t.reals a=s.reals a
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

structure Prefix (s t : Machine.State) (L : Arena p r m H N) (z : Layout) (c : Schedule) (v : Fin n → Batch r N)
    (j : ℕ) : Prop extends Frame s t L z n (c.width+1) where
  live : Live L z c.width c.sweeps (RecursiveTraining.run c j (past v j)).1 j L.rotated L.noise t
  matrices : Matrices t z.C (trained c (past v j))

theorem execute (xs : List Bool) (tape : Tape d obs) (s : Machine.State) (L : Arena p r m H N) (z : Layout)
    (c : Schedule) (b : Banks L z n (c.width+1)) (screen : PhysicalMask.Mask m H)
    (Q : PhysicalSplit.Rotation p) (hd : r+r+m≤p) (base : ℝ) (scale : Fin (J+1))
    (rows : Fin n → Fin N → PhysicalViews.Row k p r)
    (rs : rowStatic L s) (ss : stageStatic z r N c.width c.sweeps s)
    (rxp : s.ints 1800=L.rotated) (rgp : s.ints 1801=L.noise)
    (ip : s.ints 2006=L.inv) (cp : s.ints 2005=z.C) (np : s.ints 1030=n)
    (mem : ∀ i : Fin n, ∀ h≤c.width+1,Memory z r h (c.width+1) i.val N)
    (inputs : ∀ i : Fin n,Inputs s (b.atLevel i) screen Q base scale (rows i))
    (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹) (tv : s.reals z.θ=c.threshold) (hn : 0≤c.clip) :
    let v := fun i u => PhysicalGrid.atScale screen Q hd base scale (rows i u)
    ∃ t k,Executes xs tape code s t k ∧ k≤cost c b ∧ Matrices t z.C (trained c v) ∧
      t.ints 1601=(RecursiveTraining.run c n v).1 ∧ Frame s t L z n (c.width+1) := by
  intro v
  obtain ⟨u,k₀,e₀,kb,ul,ct,ui,ud⟩ := started xs tape s L z L.rotated L.noise rs ss rxp rgp ip cp np
  have initial : Prefix s u L z c v 0 := by
    refine ⟨⟨ui,fun j _ => congrFun ud.1 j,ud.2.2.1,ud.2.2.2.1,ud.2.1,ud.2.2.2.2⟩,ul,?_⟩
    intro i; exact Fin.elim0 i
  have advance (j : ℕ) (hj : j<n) (a : Machine.State) (st : Prefix s a L z c v j) (_ : a.ints 1807=n-j) :
      ∃ t k,Executes xs tape MachineScaleControl.body (setI a 1807 (n-(j+1))) t k ∧ k≤bodyCap c b ∧
        Prefix s t L z c v (j+1) ∧ t.ints 1807=n-(j+1) := by
    let i : Fin n := ⟨j,hj⟩
    let w := setI a 1807 (n-(j+1))
    let h := (RecursiveTraining.run c j (past v j)).1
    have hh : h≤c.width+1 := RecursiveLayerData.width c _
    have buf := mem i h hh
    have wl : Live L z c.width c.sweeps h j L.rotated L.noise w :=
      st.live.copy (fun x _ hi _ _ _ _ => by simp [w,setI,write,show x≠1807 by omega])
    obtain ⟨y,kr,er,br,read,yi,yr,ys,yc,yo⟩ :=
      MachineTrainingRows.execute xs tape w (b.atLevel i) screen Q hd base scale (rows i)
        (b.fixed i wl) (b.carry i (inputs i) st.real)
    have yreg (x : ℕ) (hl : MachineTrainingRows.Kept x ∨ 1765 ≤ x) : y.ints x=w.ints x :=
      hl.elim (yi x) (MachineUpperFrame.keep er (by decide : MachineUpperFrame.privateBelow 1765 MachineTrainingRows.code))
    have yl : Live L z c.width c.sweeps h j L.rotated L.noise y :=
      wl.copy (fun x lo hi gap h₁ h₂ h₃ => yreg x (by unfold MachineTrainingRows.Kept; omega))
    have ymat : Matrices y z.C (trained c (past v j)) := by
      apply matAt (s:=a) _ st.matrices
      intro x lo hi
      have len : (trained c (past v j)).length=j := lengthData .. 
      rw [len] at hi
      have up := cursorMono z r (c.width+1) hj.le
      exact yr x (by have := buf.buf.lc; omega) (b.coeffSafe x lo (Nat.lt_of_lt_of_le hi up))
    have data (x : ℕ) (lo : 30≤x) (hi : x<z.G1) : y.reals x=s.reals x := by
      have pr := b.low lo hi
      exact (yr x lo pr.2.1).trans (st.real x pr)
    have raw : Rows y z.T z.W z.V (v i) := by
      rw [b.tag,b.pos,b.neg]; exact read
    obtain ⟨w',ks,es,bs,rank_,matrix,fr⟩ := MachineTrainingStage.execute xs tape y z c (past v j) (v i)
      yl.ports buf raw ymat ((data _ buf.buf.lh buf.buf.hg).trans hv) ((data _ buf.buf.li buf.buf.ig).trans iv)
      ((data _ buf.θlo buf.θhigh).trans tv) hn
    have w'l : Live L z c.width c.sweeps h j L.rotated L.noise w' :=
      yl.copy (fun x lo hi gap _ _ _ => fr.regs x (by omega) gap)
    obtain ⟨t,km,em,bm,tl,ti,td⟩ := moved xs tape w' L z w'l _ rank_
    have full := er.seq (es.seq em)
    have preg (x : ℕ) (hi : Persistent x ∨ x=1807) :
        t.ints x=w.ints x := (ti x hi).trans ((fr.regs x (by unfold Persistent at hi; omega) (by unfold Persistent at hi; omega)).trans (yreg x (by unfold Persistent at hi; unfold MachineTrainingRows.Kept; omega)))
    have ru : MachineTrainingRows.cap (b.atLevel i)≤Finset.univ.sup (fun i : Fin n => MachineTrainingRows.cap (b.atLevel i)) :=
      Finset.le_sup (f:=fun i : Fin n => MachineTrainingRows.cap (b.atLevel i)) (Finset.mem_univ i)
    have su : cap z r h j N c.width c.sweeps ≤ (Finset.range n).sup fun j =>
        (Finset.range (c.width+2)).sup fun h => cap z r h j N c.width c.sweeps :=
      (Finset.le_sup (f:=fun h => cap z r h j N c.width c.sweeps) (Finset.mem_range.mpr (by omega))).trans
        (Finset.le_sup (f:=fun j => (Finset.range (c.width+2)).sup fun h => cap z r h j N c.width c.sweeps)
          (Finset.mem_range.mpr hj))
    have rr := activeNext c v i
    have mm := trainedNext c v i
    refine ⟨t,_,full,?_,⟨⟨?_,?_,td.2.2.1.trans (fr.samples.trans (ys.trans st.samples)),
      td.2.2.2.1.trans (fr.coins.trans (yc.trans st.coins)),?_,td.2.2.2.2.trans (fr.output.trans (yo.trans st.output))⟩,
      ?_,?_⟩,?_⟩
    · change kr+(ks+km)≤_; unfold bodyCap; change ks≤cap z r h j N c.width c.sweeps at bs; omega
    · intro x hi; exact (preg x (Or.inl hi)).trans (by simpa [w,setI,write,show x≠1807 by unfold Persistent at hi; omega] using st.reg x hi)
    · intro x pr
      have same : w'.reals x=y.reals x := by
        obtain ⟨lo,_,⟨up,g₁,g₂,g,sep⟩|hi⟩ := pr
        · apply fr.low x lo up g₁ g₂ g
          obtain low|high := sep
          · left; unfold cursor; omega
          · right; rw [←cursorSucc]; exact (cursorMono z r _ hj).trans high
        · exact fr.high _ hi
      exact (congrFun td.1 _).trans (same.trans ((yr x pr.1 pr.2.1).trans (st.real x pr)))
    · exact (MachineAffineFrame.inputPos full (by decide)).trans st.inputPos
    · rw [rr]; exact tl
    · rw [mm]; exact matAt (fun x _ _ => congrFun td.1 x) matrix
    · simpa [w,setI,write] using preg 1807 (Or.inr rfl)
  obtain ⟨t,kl,el,bl,st,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape MachineScaleControl.body 1807 n (bodyCap c b)
    (fun j a => Prefix s a L z c v j) advance 0 (by omega) u initial (by simpa using ct)
  have full := e₀.seq el
  refine ⟨t,_,full,?_,?_,?_,st.toFrame⟩
  · unfold cost; simp only [Nat.sub_zero] at bl; omega
  · simpa only [pastFull] using st.matrices
  · simpa only [pastFull] using st.live.width

end SeparatedGMM.MachineScaleTraining
