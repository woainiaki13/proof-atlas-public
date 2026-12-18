import SeparatedGMM.MachineBilinearRow
import SeparatedGMM.MachineTensorNetwork

/-! Row-major matrix of fixed complex coordinate formulas. Tensor formation
and in-place symmetric Gram accumulation share this two-loop machine. -/
noncomputable section
namespace SeparatedGMM.MachineBilinearPlane
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineBilinearCell MachineTensorRow
open MachineBilinearRow

def ptrs (A B C D O G : ℕ) : Fin 11 → ℕ := ![A,A+1,B,B+1,C,C+1,D,D+1,O,O+1,G]
def setup : List Assignment := [.copy 50 70,.copy 51 70,.inc 51,.copy 52 71,.copy 53 71,.inc 53,
  .copy 54 72,.copy 55 72,.inc 55,.copy 56 73,.copy 57 73,.inc 57,.copy 58 74,.copy 59 74,.inc 59,
  .copy 60 75,.copy 61 77]
def move : List Assignment := [.inc 70,.inc 70,.inc 71,.inc 71,.copy 74 58]
def body (op : E) := Stmt.seq (assignments setup) (.seq (MachineBilinearRow.code op) (assignments move))
def code (op : E) := countdown 76 (body op)
def per (op : E) (n : ℕ) := 136+((MachineBilinearCell.cost op+120)*n+8)+40

structure Bank (s : State) (A B C D O G n : ℕ) : Prop where
  a : s.ints 70=A
  b : s.ints 71=B
  c : s.ints 72=C
  d : s.ints 73=D
  o : s.ints 74=O
  g : s.ints 75=G
  cols : s.ints 77=n

structure Safe (A B C D O G m n : ℕ) : Prop where
  la : 30≤A
  lb : 30≤B
  lc : 30≤C
  ld : 30≤D
  lg : 30≤G
  ra : A+2*m+1≤O
  rb : B+2*m+1≤O
  rc : C+2*n+1<O
  rd : D+2*n+1<O
  rg : G<O

def rowCoord (s : State) (A B C D O G k : ℕ) := coord s (ptrs A B C D O G) k

structure Moved (s t : State) (A B C D O G m n : ℕ) : Prop where
  bank : Bank t (A+2*m) (B+2*m) C D (O+2*(m*n)) G n
  regs : ∀ j,j<50 → t.ints j=s.ints j
  reals : ∀ j,30≤j → j<O ∨ O+2*(m*n)≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem one {d N} (xs : List Bool) (tape : Tape d N) (s : State) (A B C D O G n : ℕ) (op : E) (fits : fit op)
    (bank : Bank s A B C D O G n) (safe : Safe A B C D O G 1 n) :
    ∃ t, Executes xs tape (body op) s t (per op n) ∧ Moved s t A B C D O G 1 n ∧ t.ints 76=s.ints 76 ∧
      (∀ k : Fin n,cell t O k=val op (rowCoord s A B C D O G k)) := by
  let a := assigned s setup
  let p := ptrs A B C D O G
  have ai (j : ℕ) (go : j<50 ∨ 61<j) : a.ints j=s.ints j := by
    have diff (k : ℕ) (h1 : 50≤k) (h2 : k≤61) : j≠k := by omega
    simp [a,setup,assigned,Assignment.act,setI,write,diff _ (by decide : 50≤50) (by decide : 50≤61),
      diff 51 (by decide) (by decide),diff 52 (by decide) (by decide),diff 53 (by decide) (by decide),diff 54 (by decide) (by decide),
      diff 55 (by decide) (by decide),diff 56 (by decide) (by decide),diff 57 (by decide) (by decide),diff 58 (by decide) (by decide),
      diff 59 (by decide) (by decide),diff 60 (by decide) (by decide),diff 61 (by decide) (by decide)]
  have pbank (i : Fin 11) : a.ints (ptr i)=p i := by
    fin_cases i <;> simp [ptr,p,ptrs,a,setup,assigned,Assignment.act,setI,write,bank.a,bank.b,bank.c,bank.d,bank.o,bank.g]
  have cnt : a.ints 61=n := by simpa [a,setup,assigned,Assignment.act,setI,write] using bank.cols
  have bounds : bounded p n := by
    obtain ⟨la,lb,lc,ld,lg,ra,rb,rc,rd,rg⟩ := safe
    refine ⟨?_,rfl,?_⟩
    · intro i; fin_cases i <;> simp [p,ptrs] <;> omega
    · intro i ne8 ne9
      fin_cases i <;> simp [p,ptrs,pos,moving] at ne8 ne9 ⊢ <;> omega
  obtain ⟨b,rb,out,f,mov⟩ := MachineBilinearRow.execute xs tape n a p op fits bounds pbank cnt
  let t := assigned b move
  have tb := assignedData move b
  have bi (j : ℕ) (hj : j<100) (outside : j<50 ∨ 61<j) : b.ints j=s.ints j :=
    (f.regs j hj (by omega) (by omega)).trans (ai j outside)
  have b58 : b.ints 58=O+2*n := by simpa [ptr,p,ptrs,pos,moving] using mov 8
  have ti (j : ℕ) (hj : j<100) (outside : j<50 ∨ 61<j) (a70 : j≠70) (a71 : j≠71) (a74 : j≠74) :
      t.ints j=s.ints j := by simp [t,move,assigned,Assignment.act,setI,write,a70,a71,a74,bi j hj outside]
  refine ⟨t,?_,⟨?_,fun j hj=>ti j (by omega) (Or.inl hj) (by omega) (by omega) (by omega),
    fun j lo outside=>(congrFun tb.1 j).trans (f.reals j lo (by simpa [p,ptrs] using outside)),f.samples,f.coins,f.output⟩,
    ti _ (by decide) (by decide) (by decide) (by decide) (by decide),out⟩
  · exact (assignmentsExec xs tape setup s).seq (rb.seq (assignmentsExec xs tape move b))
  · constructor <;> simp [t,move,assigned,Assignment.act,setI,write,b58,bi 70 (by decide) (by decide),
      bi 71 (by decide) (by decide),bi 72 (by decide) (by decide),bi 73 (by decide) (by decide),
      bi 75 (by decide) (by decide),bi 77 (by decide) (by decide),bank.a,bank.b,bank.c,bank.d,bank.g,bank.cols]


def values (a b c d z : ℂ) (g : ℝ) : Fin 11 → ℝ := ![a.re,a.im,b.re,b.im,c.re,c.im,d.re,d.im,z.re,z.im,g]
def plane {m n} (s : State) (O : ℕ) (Z : Fin m → Fin n → ℂ) := ∀ i j,cell s O (i.val*n+j.val)=Z i j

theorem rowValues (s : State) (A B C D O G i : ℕ) : rowCoord s A B C D O G i =
    values (atCell s A) (atCell s B) (cell s C i) (cell s D i) (cell s O i) (s.reals G) := by
  funext j; fin_cases j <;> simp +arith [rowCoord,coord,ptrs,pos,moving,values,cell,atCell]

theorem execute {d N m n} (xs : List Bool) (tape : Tape d N) (s : State) (A B C D O G : ℕ)
    (op : E) (fits : fit op) (bank : Bank s A B C D O G n) (safe : Safe A B C D O G m n) (cnt : s.ints 76=m)
    (x y : Fin m → ℂ) (u v : Fin n → ℂ) (Z : Fin m → Fin n → ℂ) (gain : ℝ)
    (rx : MachineTensorNetwork.Vector s A x) (ry : MachineTensorNetwork.Vector s B y)
    (ru : MachineTensorNetwork.Vector s C u) (rv : MachineTensorNetwork.Vector s D v) (rz : plane s O Z) (rg : s.reals G=gain) :
    ∃ t, Executes xs tape (code op) s t ((per op n+24)*m+8) ∧
      plane t O (fun i j => val op (values (x i) (y i) (u j) (v j) (Z i j) gain)) ∧ Moved s t A B C D O G m n := by
  induction m generalizing s A B O with
  | zero=>
    exact ⟨s,.untilDone (s:=s) (g:=.zero 76) cnt,fun i=>Fin.elim0 i,
      ⟨by simpa using bank,fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩⟩
  | succ m ih=>
    let a := setI s 76 m
    have ai (j : ℕ) (h : j≠76) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have bankA : Bank a A B C D O G n := by
      cases bank; constructor <;> rw [ai _ (by decide)] <;> assumption
    have dec_ : Executes xs tape (.prim (.dec 76) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    obtain ⟨la,lb,lc,ld,lg,ra,rb,rc,rd,glo⟩ := safe
    obtain ⟨b,first,f,bc,head⟩ := one xs tape a A B C D O G n op fits bankA
      ⟨la,lb,lc,ld,lg,by omega,by omega,rc,rd,glo⟩
    have bound : 30≤O := by omega
    have br (j : ℕ) (lo : 30≤j) (out : j<O ∨ O+2*n≤j) : b.reals j=s.reals j := f.reals j lo (by simpa using out)
    have past (j : ℕ) (lo : 30≤j) (out : j+1<O ∨ O+2*n≤j) : atCell b j=atCell s j := by
      unfold atCell; rw [br _ lo (by omega),br _ (by omega) (by omega)]
    have omegaA (k : ℕ) : A+2+2*k=A+2*(k+1) := by omega
    have omegaB (k : ℕ) : B+2+2*k=B+2*(k+1) := by omega
    have shifted (i : Fin m) (j : Fin n) : O+2*n+2*(i.val*n+j.val)=O+2*((i.val+1)*n+j.val) := by ring
    have newbank : Bank b (A+2) (B+2) C D (O+2*n) G n := by simpa using f.bank
    obtain ⟨t,run,out,ft⟩ := ih b (A+2) (B+2) (O+2*n) newbank
      ⟨by omega,by omega,lc,ld,lg,by omega,by omega,by omega,by omega,by omega⟩
      (by simpa [a,setI,write] using bc) (fun i=>x i.succ) (fun i=>y i.succ) (fun i j=>Z i.succ j)
      (by intro i; rw [cell,past _ (by omega) (Or.inl (by omega)),omegaA]; exact rx i.succ)
      (by intro i; rw [cell,past _ (by omega) (Or.inl (by omega)),omegaB]; exact ry i.succ)
      (by intro j; rw [cell,past _ (by omega) (Or.inl (by omega))]; exact ru j)
      (by intro j; rw [cell,past _ (by omega) (Or.inl (by omega))]; exact rv j)
      (by intro i j; rw [cell,past _ (by omega) (Or.inr (by omega)),shifted]; exact rz i.succ j)
      ((br G lg (Or.inl glo)).trans rg)
    have nz : ¬(Guard.zero 76).holds s := by change s.ints 76≠0; omega
    refine ⟨t,?_,?_,⟨?_,fun j hj=>(ft.regs j hj).trans ((f.regs j hj).trans (ai _ (by omega))),?_,
      ft.samples.trans f.samples,ft.coins.trans f.coins,ft.output.trans f.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq first) run using 1; ring
    · intro i j
      refine Fin.cases ?_ (fun k=>?_) i
      · change cell t O (0*n+j.val)=_
        simp only [Nat.zero_mul,Nat.zero_add]
        have still : cell t O j=cell b O j := by unfold cell atCell; rw [ft.reals _ (by omega) (Or.inl (by omega)),ft.reals _ (by omega) (Or.inl (by omega))]
        have ab : atCell a A=x 0 := by simpa [cell] using rx 0
        have bb : atCell a B=y 0 := by simpa [cell] using ry 0
        have z0 : cell a O j=Z 0 j := by simpa using rz 0 j
        rw [still,head,rowValues,ab,bb,show cell a C j=u j from ru j,show cell a D j=v j from rv j,z0,show a.reals G=gain from rg]
      · have eq := out k j
        unfold cell at eq ⊢
        rw [shifted] at eq; exact eq
    · have ob : O+2*n+2*(m*n)=O+2*((m+1)*n) := by ring
      simpa +arith [ob,Nat.add_mul] using ft.bank
    · intro j lj esc
      rw [Nat.succ_mul m n] at esc
      exact (ft.reals j lj (by omega)).trans (br j lj (by omega))

end SeparatedGMM.MachineBilinearPlane
