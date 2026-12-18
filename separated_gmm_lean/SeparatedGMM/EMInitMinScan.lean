import SeparatedGMM.EMInitMinCell
import SeparatedGMM.EMSampling

/-! Full component scan of the old parameter rows. The exact weight sum and
the minimum of the old standard deviations are computed in physical registers. -/
namespace SeparatedGMM.EMInitMinScan
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
open MachineEMLayout (Params row)
variable {d k n : ℕ}
noncomputable def weightAt (q : Parameters k d) (j : ℕ) : ℝ := if h : j<k then q.weight ⟨j,h⟩ else 0

def Safe (dep l : ℕ) := l≠ptr 45 ∧ l≠ptr 49 ∧ ∀ m,dep≤m → l≠counter m
structure Slice (dep p i : ℕ) (s u : State) (q : Parameters k d) : Prop where
  ints : ∀ j,Safe dep j → u.ints j=s.ints j
  pc : u.ints (ptr 45)=row p d i
  mem : ∀ j,j≠4 → j≠21 → u.reals j=s.reals j
  sum : readR u 21=∑ j∈Finset.range i,weightAt q j
  found : ∃ a : Fin k,readR u 4=q.scale a
  lower : ∀ j : Fin k,j.val < i → readR u 4≤q.scale j

theorem scan (xs : List Bool) (tape : Tape d n) (dep p : ℕ) (s : State) (q : Parameters k d)
    (f : Fixed s) (z : readR s 0=0) (di : s.ints 0=d) (ki : s.ints 1=k)
    (pc : s.ints (ptr 45)=p) (hp : 22<p) (hk : 0<k) (par : Params s p q)
    (wp : ∀ i,0<q.weight i) (sum0 : readR s 21=0) (start : readR s 4=q.scale ⟨0,hk⟩) :
    ∃ t,Runs xs tape (.bounded .comps EMInitMinCell.code) dep s t ∧
      readR t 21=1 ∧ readR t 4=EMSampling.minimum q hk ∧
      (∀ j,Safe dep j → t.ints j=s.ints j) ∧ ∀ j,j≠4 → j≠21 → t.reals j=s.reals j := by
  let P := fun i u => Slice dep p i s u q
  have init : P 0 s := ⟨fun _ _ => rfl,by simpa using pc,fun _ _ _ => rfl,by simpa using sum0,⟨_,start⟩,by simp⟩
  obtain ⟨t,ex,ht⟩ := count (xs:=xs) (tape:=tape) (body:=EMInitMinCell.code) (bound:=.comps) (dep:=dep) ki P init
    (fun j a r h => by
      refine ⟨?_,?_,h.mem,?_,?_,?_⟩
      · intro l hl; simpa [setI,write,hl.2.2 dep le_rfl] using h.ints l hl
      · simpa [setI,write,ptr_ne_counter] using h.pc
      · simpa [readR,realReg,setI,write,ptr_ne_counter] using h.sum
      · simpa [readR,realReg,setI,write,ptr_ne_counter] using h.found
      · simpa [readR,realReg,setI,write,ptr_ne_counter] using h.lower)
    (fun j hj u h => by
      let i : Fin k := ⟨j,hj⟩
      have uf : Fixed u := fun l hl => (h.ints _ ⟨by unfold ptr; omega,by unfold ptr; omega,
        fun m _ => ptr_ne_counter l m⟩).trans (f l hl)
      have zero : readR u 0=0 := by
        change u.reals (u.ints (ptr 0))=_
        rw [uf 0 (by decide),h.mem 0 (by decide) (by decide)]
        simpa [readR,realReg,f 0 (by decide)] using z
      have nz : Safe dep 0 := ⟨by decide,by decide,fun m _ => by unfold counter; omega⟩
      have pr : 22<row p d j := by unfold row; omega
      have oldw : u.reals (row p d j)=q.weight i := (h.mem _ (by omega) (by omega)).trans (par.weight i)
      have olds : u.reals (row p d j+1+d)=q.scale i := (h.mem _ (by omega) (by omega)).trans (par.scale i)
      obtain ⟨v,ev,hv⟩ := EMInitMinCell.exec xs tape (dep+1) u pr h.pc uf zero ((h.ints 0 nz).trans di)
        (by rw [oldw]; exact wp i) (by rw [olds]; exact q.positive i)
      have vm := hv.minimum.trans (congrArg (fun r => min r (readR u 4)) olds)
      refine ⟨v,ev,hv.ints _ (Ne.symm (ptr_ne_counter 45 dep)) (Ne.symm (ptr_ne_counter 49 dep)) (by unfold counter; omega),
        ?_,?_,?_,?_,?_,?_⟩
      · intro l hl; exact (hv.ints l hl.1 hl.2.1 (hl.2.2 (dep+1) (by omega))).trans (h.ints l hl)
      · rw [hv.pc,MachineEMLayout.row_succ]
      · intro l h4 h21; exact (hv.mem l h4 h21).trans (h.mem l h4 h21)
      · rw [hv.weight,h.sum,oldw,Finset.sum_range_succ]; simp [weightAt,hj,i]
      · by_cases le : (q.scale i:ℝ)≤readR u 4
        · exact ⟨i,vm.trans (min_eq_left le)⟩
        · obtain ⟨b,eq⟩ := h.found; exact ⟨b,(vm.trans (min_eq_right (le_of_not_ge le))).trans eq⟩
      · intro l hl
        by_cases eq : l.val=j
        · have v' : l=i := Fin.ext eq; subst l; rw [vm]; exact min_le_left .. 
        · rw [vm]; exact (min_le_right ..).trans (h.lower l (by omega)))
  have tot := ht.sum
  rw [←Fin.sum_univ_eq_sum_range] at tot
  have one : (∑ j : Fin k,(q.weight j:ℝ))=1 := by exact_mod_cast q.total
  have weight : readR t 21=1 := tot.trans (by simpa [weightAt] using one)
  obtain ⟨a,found⟩ := ht.found
  obtain ⟨b,minimum⟩ := EMSampling.minimum_exists q hk
  refine ⟨t,ex,weight,le_antisymm ?_ ?_,ht.ints,ht.mem⟩
  · rw [minimum]; exact ht.lower b b.isLt
  · rw [found]; exact EMSampling.minimum_le q hk a

end SeparatedGMM.EMInitMinScan
