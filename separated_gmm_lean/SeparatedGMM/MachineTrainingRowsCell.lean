import SeparatedGMM.MachineTrainingRowsData

namespace SeparatedGMM.MachineTrainingRowsCell
open Machine MachineCompiler MachineInput MachineSigns MachineViewPart MachinePhysicalViews MachinePairStats MachineAtScale
open MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingBatch MachineTensorNetwork TensorPhysicalArray
open PhysicalSplit PhysicalEdge
variable {D obs p r m H N k J : ℕ}
def code := Stmt.seq MachineTrainingRowsPorts.code (.seq MachineAtScale.code MachineTrainingRowsData.tag)
def limit (r m H : ℕ) := MachinePairStats.cost MachineRealFold.sqDist m+MachineMask.scanCost m*H+
  viewCost true r+viewCost false r+80

structure Result (s t : State) (L : Arena p r m H N) (i : Fin N) (v : TrainingViews.View r) : Prop where
  flag : t.reals (L.tags+i)=MachineGramCursor.flag v
  row : payload t (vplus L i) (vminus L i) v
  keep : ∀ j,j<20 ∨ 200≤j ∧ j<1740 → t.ints j=s.ints j
  mem : ∀ j,30≤j → j≠L.tags+i → (j<vplus L i ∨ vplus L i+2*r≤j) →
    (j<vminus L i ∨ vminus L i+2*r≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  out : t.outputRev=s.outputRev

set_option maxHeartbeats 1400000 in
theorem execute (xs : List Bool) (tape : Tape D obs) (s : State) (L : Arena p r m H N)
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (a : Fin (J+1))
    (rows : Fin N → PhysicalViews.Row k p r) (i : Fin N)
    (bank : Fixed L s) (idx : s.ints 1715=i) (data : Inputs s L screen Q base a rows) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost L i+limit r m H ∧
      Result s t L i (PhysicalGrid.atScale screen Q hd base a (rows i)) := by
  obtain ⟨u,eu,reg,maskReg,ui,ud⟩ := MachineTrainingRowsPorts.run xs tape s L i bank idx
  have d' := data.carry (t:=u) (fun j _ _ => congrFun ud.1 j)
  have xe := rowEnd (a:=p+p) i
  have ge := rowEnd (a:=r+r) i
  have ve := rowEnd (a:=2*r) i
  have xl := L.rotatedLo
  have gl := L.noiseLo
  have ax := L.rotEnd
  have ag := L.noiseEnd
  have ga := L.gainEnd
  have ia := L.invEnd
  have tag_ := L.tagEnd
  have full := L.plusEnd
  have mem : Mem r (x L i) (x L i+p) (g L i) L.gain L.inv (vplus L i) (vminus L i) := by
    have eq : r+r=2*r := by omega
    refine ⟨?_,?_,?_,L.gainLo,L.invLo,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [x,g,vplus,vminus] <;> first | omega | (rw [eq] at *; omega)
  have mreg : MaskBank u screen (x L i) (x L i+p) r :=
    ⟨maskReg.cnt,maskReg.mReg,maskReg.xp,maskReg.yp,maskReg.cr ▸ L.centersLo,maskReg.rr ▸ L.radiiLo,
      maskReg.lim ▸ L.limitLo,maskReg.cr ▸ d'.center,maskReg.rr ▸ d'.radius,
      by change u.reals (u.ints 35)=_; rw [maskReg.lim,d'.threshold]⟩
  obtain ⟨v,c,ev,bc,vv,vi,_,vs,vc,vo⟩ := MachineAtScale.execute xs tape u screen Q hd base a (rows i)
    _ _ _ _ _ _ _ reg mem mreg (d'.left i) (d'.right i) (d'.gaussian i) d'.inverse d'.jitter
  have vt := (vi 40 (by decide) (by decide)).trans maskReg.tag
  have beforeP : L.tags+i<vplus L i := by unfold vplus; omega
  have beforeM : L.tags+i<vminus L i := by unfold vminus; omega
  obtain ⟨t,tcost,et,tcB,ti,tagval,payload_,tr,ts,tc,to_⟩ := MachineTrainingRowsData.tagExec xs tape v _ _ _ _ vt beforeP beforeM vv
  have fo := MachineTrainingRowsFrame.keeps xs tape u v c screen Q hd (rows i) _ _ _ _ _ _ _
    reg mem mreg (d'.left i) (d'.right i) ev
  refine ⟨t,_,eu.seq (ev.seq et),by dsimp [limit]; omega,tagval,payload_,?_,?_,
    ts.trans (vs.trans ud.2.2.1),tc.trans (vc.trans ud.2.2.2.1),to_.trans (vo.trans ud.2.2.2.2)⟩
  · intro j h; rw [ti]
    apply Eq.trans _ (ui j (by omega))
    obtain lo|⟨hi,_⟩ := h
    · exact vi j (by omega) (by omega)
    · exact MachineUpperFrame.keep ev (bound:=200) (by decide) hi
  · intro j lo nt nw nv; exact (tr j nt).trans ((fo j lo nw nv).trans (congrFun ud.1 j))

end SeparatedGMM.MachineTrainingRowsCell
