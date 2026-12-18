import SeparatedGMM.MachineTrainingStageABI
import SeparatedGMM.MachineLearnedPacking
namespace SeparatedGMM.MachineTrainingStage
open Machine MachineCompiler MachineInput MachineLayerVars MachineNatural MachineGramObservation

private theorem sameAt {f : ℕ → ℕ} {l : List Op} {i : ℕ} (avoid : ∀ o ∈ l, o.dst ≠ i) :
    values f l i=f i := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [show values f (a::l) i=values (a.act f) l i from rfl,ih (fun o ho=>avoid o (List.mem_cons_of_mem a ho))]
    simp [Op.act,write,Ne.symm (avoid a List.mem_cons_self)]

private theorem low (l : List Op) (ok : l.all fun o => decide (o.dst<1000)) (f : ℕ → ℕ) (i : ℕ) (hi : 1000 ≤ i) :
    values f l i=f i := by
  apply sameAt; intro o ho
  have h : o.dst<1000 := of_decide_eq_true ((List.all_eq_true.mp ok) o ho)
  omega

structure CovArgs (s : State) (z : Layout) (r h j N K : ℕ) : Prop where
  pre : PrefixBank s K r j h z.C z.P z.O z.G
  gram : MachineGramUpdate.Input s (r*h) z.X z.Y z.A z.H z.G1 z.G2 z.G z.I
  w : s.ints 26=z.W
  v : s.ints 27=z.V
  tags : s.ints 35=z.T
  count : s.ints 38=N
  stride : s.ints 34=2*r
  flag : s.ints 31=r*h-1

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
theorem setupExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (z : Layout) (r h j N M sw : ℕ)
    (pt : Ports s z r h j N M sw) :
    ∃ t k, Executes xs tape (cmd setup) s t k ∧ k≤(40+32*h)*r+32*r+500 ∧ CovArgs t z r h j N (M+1) ∧
      (∀ i, 1000 ≤ i → i < 1698 → t.ints i=s.ints i) ∧ SameData s t := by
  obtain ⟨t,ex,vals,fr⟩ := MachineLayerVars.execute xs tape setup (by decide) s s.ints (fun _ _=>rfl)
  have v (i : ℕ) (lt : i < 1698) := vals i lt
  have p (i : ℕ) (l : 1600 ≤ i) (u : i ≤ 1625) := pt i l u
  have rr : s.ints 1600=r := p 1600 (by decide) (by decide)
  have hh : s.ints 1601=h := p 1601 (by decide) (by decide)
  have kk : s.ints 1602=M+1 := p 1602 (by decide) (by decide)
  refine ⟨t,_,ex,?_,?_,fun i lo hi=>(v i hi).trans (low setup (by decide) _ i lo),fr⟩
  · simp [setup,MachineLayerVars.cost,Op.cost,Op.act,Op.dst,write,rr,hh]
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · exact (v _ (by decide)).trans (p 1602 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1600 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1609 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1610 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1611 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1604 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1601 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1621 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1612 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1613 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1614 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1617 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1619 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1620 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1621 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1618 (by decide) (by decide))
    · apply (v 18 (by decide)).trans
      change s.ints 1600*s.ints 1601=_
      rw [rr,hh]
      try ring
    · exact (v _ (by decide)).trans (p 1607 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1608 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1606 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1605 (by decide) (by decide))
    · apply (v 34 (by decide)).trans
      change s.ints 1600+s.ints 1600=_
      rw [rr]
      try ring
    · apply (v 31 (by decide)).trans
      change s.ints 1600*s.ints 1601-1=_
      rw [rr,hh]
      try ring

structure JacobiArgs (s : State) (z : Layout) (r h M sw : ℕ) : Prop where
  pack : MachineLearnedPacking.Input s r h z.A z.U z.D M z.θ
  u : s.ints 699=z.U
  a : s.ints 701=z.A
  dim : s.ints 700=r*h
  sweeps : s.ints 697=sw

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
theorem packingExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (z : Layout) (r h j N M sw : ℕ)
    (pt : Ports s z r h j N M sw) :
    ∃ t k, Executes xs tape (cmd packing) s t k ∧ k≤(40+32*h)*r+32*(r*h)+96*(M+1+h+1)+500 ∧ JacobiArgs t z r h M sw ∧
      (∀ i, 1000 ≤ i → i < 1698 → t.ints i=s.ints i) ∧ SameData s t := by
  obtain ⟨t,ex,vals,fr⟩ := MachineLayerVars.execute xs tape packing (by decide) s s.ints (fun _ _=>rfl)
  have v (i : ℕ) (lt : i < 1698) := vals i lt
  have p (i : ℕ) (l : 1600 ≤ i) (u : i ≤ 1625) := pt i l u
  have rr : s.ints 1600=r := p 1600 (by decide) (by decide)
  have hh : s.ints 1601=h := p 1601 (by decide) (by decide)
  have kk : s.ints 1602=M+1 := p 1602 (by decide) (by decide)
  refine ⟨t,_,ex,?_,?_,fun i lo hi=>(v i hi).trans (low packing (by decide) _ i lo),fr⟩
  · simp [packing,MachineLayerVars.cost,Op.cost,Op.act,Op.dst,Op.value,write,rr,hh,kk]
    omega
  · refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · exact (v _ (by decide)).trans (p 1600 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1601 (by decide) (by decide))
    · apply (v 43 (by decide)).trans
      change s.ints 1600*s.ints 1601+s.ints 1600*s.ints 1601=_
      rw [rr,hh]
      try ring
    · apply (v 44 (by decide)).trans
      change s.ints 1602-s.ints 1601+(s.ints 1602-s.ints 1601)=_
      rw [kk,hh]
      try ring
    · apply (v 32 (by decide)).trans
      change s.ints 1600*s.ints 1601=_
      rw [rr,hh]
      try ring
    · exact (v _ (by decide)).trans (p 1614 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1615 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1616 (by decide) (by decide))
    · apply (v 48 (by decide)).trans
      change s.ints 1600*s.ints 1601+s.ints 1600*s.ints 1601+1+1=_
      rw [rr,hh]
      try ring
    · exact (v _ (by decide)).trans (p 1622 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1625 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1603 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1615 (by decide) (by decide))
    · exact (v _ (by decide)).trans (p 1614 (by decide) (by decide))
    · apply (v 700 (by decide)).trans
      change s.ints 1600*s.ints 1601=_
      rw [rr,hh]
      try ring
    · exact (v _ (by decide)).trans (p 1623 (by decide) (by decide))

end SeparatedGMM.MachineTrainingStage
