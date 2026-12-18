import SeparatedGMM.MachineAnnulusLocate
import SeparatedGMM.MachineAnnulusTable

/-! One query of the materialized candidates yields either no row or the
least-member occurrence of its maximal passing group. -/
namespace SeparatedGMM.MachineAnnulusPick
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusMaximal MachineAnnulusPrefix MachineAnnulusTable

def bindQuery : List Assignment := [.copy 390 435,.copy 391 432,.copy 392 431,.copy 397 433,.copy 399 434]
def bindTest : List Assignment := [.const 426 1,.const 427 3]
def stop := Stmt.prim (.iconst 425 0) rfl
def test := Stmt.branch (.le 426 427) stop MachineAnnulusLocate.command
def command := Stmt.seq (assignments bindQuery) (.seq MachineAnnulusMaxScan.command
  (.seq (assignments bindTest) (.seq (.prim (.literal 427 0) rfl) test)))
def budget (m N : ℕ) := (32*m+112)*N+(40+64*m)*N+40*m+248

structure Tables {m E} [PseudoMetricSpace E] (s : State) (X : Fin m → E) (w : ℕ) : Prop where
  masks : 8≤s.ints 430
  cards : 8≤s.ints 431
  flags : 8≤s.ints 432
  count : s.ints 433=MachineAnnulusTable.count m
  width : s.ints 434=m
  table : ∀ (k : Fin (MachineAnnulusTable.count m)) (i : Fin m),
    s.reals (s.ints 430+k.val*m+i)=mask (MachineAnnulusTable.table X k) i
  card : ∀ k : Fin (MachineAnnulusTable.count m), s.reals (s.ints 431+k)=(MachineAnnulusTable.table X k).card
  pass : ∀ k : Fin (MachineAnnulusTable.count m), s.reals (s.ints 432+k)=
    (if LowInitializer.passes X w (MachineAnnulusTable.table X k) then 1 else 0)

structure Frame (s t : State) : Prop extends MachineAnnulusScan.IO s t where
  regs : ∀ j, j<390 ∨ j=422 ∨ j=423 ∨ j=424 ∨ 429<j → t.ints j=s.ints j
  memory : ∀ z, 8≤z → t.reals z=s.reals z

def Result {m E} [PseudoMetricSpace E] (s t : State) (X : Fin m → E) (w : ℕ) (j : Fin m) :=
  (first? X w j=none ∧ t.ints 425=0) ∨
  ∃ i : Fin (MachineAnnulusTable.count m), first? X w j=some (table X i) ∧ t.ints 425=1 ∧
    t.ints 417=s.ints 430+i.val*m

theorem pickExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → E) (w : ℕ) (j : Fin m) (h : Tables s X w)
    (idx : s.ints 422=j) (ptr : s.ints 435=s.ints 430+j) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m (count m) ∧ Frame s t ∧ Result s t X w j := by
  let a := assigned s bindQuery
  have lay := h.masks
  have mm (k : Fin (count m)) : a.reals (a.ints 390+k.val*m)=mask (table X k) j := by
    change s.reals (s.ints 435+k.val*m)=_; rw [ptr]; simpa [Nat.add_right_comm] using h.table k j
  obtain ⟨b,bc,query_,cap,ans,mem,io,regs⟩ := MachineAnnulusMaxScan.queryFrameExec xs tape a X w j _ (coverage X)
    (show 8≤s.ints 435 by omega) h.flags h.cards h.count h.width mm h.pass h.card
  let e := assigned b bindTest
  let z := setR e 427 0
  have zero : Executes xs tape (.prim (.literal 427 0) rfl) e z 8 := by apply Executes.prim; simp [z,setR,Machine.step,place]
  have zi (u : ℕ) (hu : u<390 ∨ 399<u) (ne : u≠426 ∧ u≠427) : z.ints u=s.ints u := by
    have ai : a.ints u=s.ints u := by simp [a,bindQuery,assigned,Assignment.act,setI,write,
      show u≠390 by omega,show u≠391 by omega,show u≠392 by omega,show u≠397 by omega,show u≠399 by omega]
    simp [z,e,bindTest,assigned,Assignment.act,setI,setR,write,ne,regs u (by omega),ai]
  have zr (p : ℕ) (big : 8≤p) : z.reals p=s.reals p := by
    change write b.reals 3 0 p=_; rw [write,if_neg (by omega)]; exact mem p big
  have bv : z.reals 1=b.reals 1 := by change write b.reals 3 0 1=_; simp [write]
  have zv : z.reals 3=0 := by change write b.reals 3 0 3=_; simp [write]
  have guard : (Guard.le 426 427).holds z ↔ b.reals 1≤0 := by change z.reals 1≤z.reals 3 ↔ _; rw [bv,zv]
  have wrap {t c} (ex : Executes xs tape test z t c) (cost : c≤(40+64*m)*(count m)+40*m+128)
      (frame_ : Frame s t) (val : Result s t X w j) : ∃ t c, Executes xs tape command s t c ∧
      c≤budget m (count m) ∧ Frame s t ∧ Result s t X w j := by
    exact ⟨t,40+(bc+(16+(8+c))),(assignmentsExec xs tape bindQuery s).seq (query_.seq
      ((assignmentsExec xs tape bindTest b).seq (zero.seq ex))),by unfold budget; omega,frame_,val⟩
  rcases ans with ⟨none_,no_⟩|⟨pos,i,ix,selected,member⟩
  · let t := setI z 425 0
    have done_ : Executes xs tape stop z t 8 := .prim rfl
    apply wrap (.yes (g:=.le 426 427) (guard.mpr none_.le) done_) (by omega)
      ⟨⟨io.samples,io.coins,io.inputPos,io.output⟩,fun u hu=>by
        change write z.ints 425 0 u=_; rw [write,if_neg (by omega),zi u (by omega) (by omega)], zr⟩
    apply Or.inl
    refine ⟨?_,rfl⟩
    cases eq : first? X w j with
    | none => rfl
    | some U =>
      have first := ((firstSpec X w j U).mp eq).1
      exact False.elim (no_ ⟨U,(winner_iff X w j U).mp first⟩)
  · have zx : z.ints 396=i.val := ix
    have low : 8≤z.ints 430 := (zi 430 (by omega) (by omega)) ▸ lay
    obtain ⟨t,tc,ex,lim,bit,least,base,ti,tr,to_⟩ := MachineAnnulusLocate.flagExec xs tape z _ i j zx
      ((zi 434 (by omega) (by omega)).trans h.width) ((zi 422 (by omega) (by omega)).trans idx) low rfl zv
      (fun u=>by rw [zi 430 (by omega) (by omega),zr _ (by omega),h.table])
    have iswin := (winner_iff X w j (table X i)).mpr ⟨selected,member⟩
    apply wrap (.no (g:=.le 426 427) (fun yes=>pos.not_ge (guard.mp yes)) ex) (by omega)
      ⟨⟨to_.samples.trans io.samples,to_.coins.trans io.coins,to_.inputPos.trans io.inputPos,to_.output.trans io.output⟩,
        fun u hu=>(ti _ (by omega)).trans (zi _ (by omega) (by omega)),fun p hp=>(tr _ (by omega)).trans (zr _ hp)⟩
    by_cases first : ∀ l∈table X i,j≤ l
    · exact Or.inr ⟨i,(firstSpec X w j _).mpr ⟨iswin,first⟩,least.mpr first,by rwa [zi 430 (by omega) (by omega)] at base⟩
    · refine Or.inl ⟨?_,by have := mt least.mp first; omega⟩
      cases eq : first? X w j with
      | none => rfl
      | some U =>
        obtain ⟨winner,minimal⟩ := (firstSpec X w j U).mp eq
        exact False.elim (first ((uniqueWinner winner iswin) ▸ minimal))

end SeparatedGMM.MachineAnnulusPick
