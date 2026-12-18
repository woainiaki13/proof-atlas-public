import SeparatedGMM.MachineAnnulusEmit

/-! One vertex iteration, keeping the selected output rows in lexicographic order. -/
namespace SeparatedGMM.MachineAnnulusReadoutStep
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusTable MachineAnnulusPrefix MachineAnnulusRows MachineAnnulusPick

def next : List Assignment := [.inc 422,.inc 435]
def body := Stmt.seq MachineAnnulusPick.command (.seq MachineAnnulusEmit.command (assignments next))
def budget (m : ℕ) := MachineAnnulusPick.budget m (count m)+48*m+80

structure Bounds {m} (s : State) (base : ℕ) : Prop where
  masks : s.ints 430+count m*m≤base
  cards : s.ints 431+count m≤base
  flags : s.ints 432+count m≤base

structure Status {m E} [PseudoMetricSpace E] (X : Fin m → E) (w k base : ℕ) (s t : State) (i : ℕ) : Prop
    extends MachineAnnulusScan.IO s t where
  tables : Tables t X w
  room : Bounds (m:=m) t base
  outputRows : MachineAnnulusEmit.Out t (earlier X w i) k base
  index : t.ints 422=i
  ptr : t.ints 435=t.ints 430+i
  regs : ∀ j, j<340 ∨ 436<j → t.ints j=s.ints j
  memory : ∀ a, 8≤a → (a<base ∨ base+k*m≤a) → t.reals a=s.reals a

theorem Tables.move {m E} [PseudoMetricSpace E] {X : Fin m → E} {w base : ℕ} {s t : State}
    (h : Tables s X w) (bounds : Bounds (m:=m) s base)
    (regs : ∀ j, 430≤j → j≤434 → t.ints j=s.ints j)
    (mem : ∀ z, 8≤z → z<base → t.reals z=s.reals z) : Tables t X w := by
  have p := regs 430 (by decide) (by decide)
  have q := regs 431 (by decide) (by decide)
  have r := regs 432 (by decide) (by decide)
  have lo := h.masks; have cl := h.cards; have fl := h.flags
  refine ⟨by rwa [p],by rwa [q],by rwa [r],(regs 433 (by decide) (by decide)).trans h.count,
    (regs 434 (by decide) (by decide)).trans h.width,?_,?_,?_⟩
  · intro ix j
    have bound := Nat.mul_le_mul_right m ix.isLt
    rw [Nat.succ_mul] at bound
    have high := bounds.masks
    have jl := j.isLt
    rw [p,mem _ (by omega) (by omega),h.table]
  · intro ix; have hi := ix.isLt; have b := bounds.cards; rw [q,mem _ (by omega) (by omega),h.card]
  · intro ix; have hi := ix.isLt; have b := bounds.flags; rw [r,mem _ (by omega) (by omega),h.pass]

theorem Bounds.move {m base} {s t : State} (h : Bounds (m:=m) s base)
    (regs : ∀ j, 430≤j → j≤434 → t.ints j=s.ints j) : Bounds (m:=m) t base :=
  ⟨by rw [regs 430 (by decide) (by decide)]; exact h.masks,by rw [regs 431 (by decide) (by decide)]; exact h.cards,
    by rw [regs 432 (by decide) (by decide)]; exact h.flags⟩

theorem increment {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (X : Fin m → E)
    (w k base : ℕ) (s z : State) (j : Fin m) (st : Status X w k base s z j.val) :
    ∃ t c, Executes xs tape body z t c ∧ c≤budget m ∧ Status X w k base s t (j.val+1) ∧ t.ints 436=z.ints 436 := by
  have b := st.room
  obtain ⟨a,ac,pick_,cap,fr,picked⟩ := MachineAnnulusPick.pickExec xs tape z X w j st.tables st.index st.ptr
  have ar (u : ℕ) (hu : u=422 ∨ u=423 ∨ u=424 ∨ 429<u) : a.ints u=z.ints u := fr.regs u (by omega)
  have aw : a.ints 434=m := (ar _ (by omega)).trans st.tables.width
  have lo : 8≤base := by have := st.tables.masks; have := b.masks; omega
  have old : MachineAnnulusEmit.Out a (earlier X w j.val) k base :=
    ⟨(ar _ (by omega)).trans st.outputRows.ptr,(ar _ (by omega)).trans st.outputRows.remaining,
      fun r i=>(fr.memory _ (by omega)).trans (st.outputRows.rows r i)⟩
  have possible : (first? X w j=none ∧ a.ints 425=0) ∨
      ∃ U, first? X w j=some U ∧ a.ints 425=1 ∧ a.ints 417+m≤base ∧ ∀ i : Fin m,a.reals (a.ints 417+i)=mask U i := by
    rcases picked with none_|⟨ix,choice,flag,ptr⟩
    · exact Or.inl none_
    · have cap_ := Nat.mul_le_mul_right m ix.isLt
      rw [Nat.succ_mul] at cap_
      have high := b.masks
      refine Or.inr ⟨_,choice,flag,by omega,?_⟩
      intro i; rw [ptr,fr.memory _ (by have := st.tables.masks; omega),st.tables.table]
  obtain ⟨e,ec,emit_,lim,out,ef⟩ := MachineAnnulusEmit.emitExec xs tape a _ _ base old aw possible
  let t := assigned e next
  have fr' (u : ℕ) (hu : u<390 ∨ 429<u) : e.ints u=z.ints u :=
    (ef.regs u (by omega) (by omega) (by omega) (by omega)).trans (fr.regs _ (by omega))
  have ti (u : ℕ) (p : u≠422) (q : u≠435) : t.ints u=e.ints u := by
    simp [t,next,assigned,Assignment.act,setI,write,p,q]
  have all (u : ℕ) (p : 430≤u) (q : u≤434) : t.ints u=z.ints u := (ti _ (by omega) (by omega)).trans (fr' _ (by omega))
  have mem (y : ℕ) (yl : 8≤y) (out_ : y<base ∨ base+k*m≤y) : t.reals y=z.reals y :=
    (ef.memory _ out_).trans (fr.memory _ yl)
  have outputRows : MachineAnnulusEmit.Out t (earlier X w (j.val+1)) k base := by
    rw [earlier_step]; exact ⟨out.ptr,out.remaining,out.rows⟩
  refine ⟨t,ac+(ec+16),pick_.seq (emit_.seq (assignmentsExec xs tape next e)),by unfold budget; omega,
    ⟨⟨ef.samples.trans (fr.samples.trans st.samples),ef.coins.trans (fr.coins.trans st.coins),
      ef.inputPos.trans (fr.inputPos.trans st.inputPos),ef.output.trans (fr.output.trans st.output)⟩,
      Tables.move st.tables b all (fun y yl ou=>mem _ yl (Or.inl ou)),b.move all,outputRows,?_,?_,
      fun u hu=>(ti _ (by omega) (by omega)).trans ((fr' _ (by omega)).trans (st.regs _ hu)),
      fun y yl ou=>(mem _ yl ou).trans (st.memory _ yl ou)⟩,(ti _ (by decide) (by decide)).trans (fr' _ (by omega))⟩
  · change e.ints 422+1=j.val+1
    rw [ef.regs _ (by decide) (by decide) (by decide) (by decide),ar _ (by omega),st.index]
  · change e.ints 435+1=t.ints 430+(j.val+1)
    rw [all _ (by omega) (by omega),fr' _ (by omega),st.ptr]; omega

end SeparatedGMM.MachineAnnulusReadoutStep
