import SeparatedGMM.MachineGridTraining
import SeparatedGMM.MachineScaleControl
import SeparatedGMM.MachinePhysicalOffsets

/-! A shared flat address plan for one phase. The packed history is persistent
across all bands. Training and group extraction reuse the tail after the graph. -/
namespace SeparatedGMM.MachinePhaseLayout
open Machine MachineCompiler MachineSchedule

structure Sizes (α : Type) where
  k : α
  p : α
  r : α
  m : α
  levels : α
  N : α
  T : α
  J : α
  last : α
  M : α
  sweeps : α
  phase : α
  H : α
  past : α
  rot : α
  raw : α
  normal : α

structure Plan (α : Type) where
  scalar : α
  unpacked : α
  radii : α
  centers : α
  transpose : α
  cutoffs : α
  inverse : α
  clip : α
  reciprocal : α
  theta : α
  g1 : α
  g2 : α
  g : α
  tags : α
  plus : α
  minus : α
  coeff : α
  adj : α
  signal : α
  work : α
  next : α
  tail : α
  seed : α
  output : α
  x : α
  y : α
  matrix : α
  vectors : α
  packed : α
  end_ : α
  rx : α
  rg : α
  panel : α
  unrotated : α
  K : α
  slab : α
  stride : α

def layout {α : Type} [Add α] [Mul α] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 5] [OfNat α 6800]
    (a : Sizes α) : Plan α :=
  let K := a.M+1
  let cap := (a.last+1)*a.T
  let grid := a.J+1
  let q := a.r*K
  let slab := K*(2*(a.r*K))
  let stride := 2*((a.levels*K)*a.r*K)
  let scalar := a.past+cap*(a.p+1)
  let unpacked := scalar+5
  let radii := unpacked+cap*a.p
  let centers := radii+cap
  let transpose := centers+cap*a.m
  let cutoffs := transpose+a.T*a.p
  let inverse := cutoffs+grid
  let clip := inverse+grid
  let reciprocal := clip+1
  let theta := reciprocal+1
  let g1 := theta+1
  let g2 := g1+1
  let g := g2+1
  let tags := g+1
  let plus := tags+a.N
  let minus := plus+a.N*(2*a.r)+2*a.r
  let coeff := minus+a.N*(2*a.r)+2*a.r
  let adj := coeff+grid*stride
  let signal := adj+a.T*a.T
  let work := signal+2*a.r
  let next := work+2*K
  let tail := next+2*K
  let seed := tail
  let output := seed+2*K
  let x := output+2*(a.levels*K)+2
  let y := x+2*q+2
  let matrix := y+2*q+2
  let vectors := matrix+2*q*(q+1)+2
  let packed := vectors+2*q+q*(2*q)+3
  let enter := 6800*a.k+a.phase*(a.levels*(a.N*2)+a.T)
  let test := enter+a.levels*(a.N*2)
  ⟨scalar,unpacked,radii,centers,transpose,cutoffs,inverse,clip,reciprocal,theta,g1,g2,g,tags,plus,minus,
    coeff,adj,signal,work,next,tail,seed,output,x,y,matrix,vectors,packed,packed+slab,
    a.rot+enter*a.p,a.normal+(a.p*a.p+a.phase*(a.levels*(a.N*(a.r+a.r)))),
    a.rot+test*a.p,a.raw+test*a.p,K,slab,stride⟩

structure Valid (a : Sizes ℕ) : Prop where
  phase : a.phase<a.last+1
  history : a.H≤(a.last+1)*a.T
  past : 30≤a.past
  rawLo : 30≤a.raw
  rotLo : 30≤a.rot
  normalLo : 30≤a.normal
  rawEnd : a.raw+MachinePhysicalOffsets.highRaw a.k (a.last+1) a.levels a.N a.T*a.p≤a.past
  rotEnd : a.rot+MachinePhysicalOffsets.highRaw a.k (a.last+1) a.levels a.N a.T*a.p≤a.past
  normalEnd : a.normal+MachinePhysicalOffsets.highNormals a.p a.r (a.last+1) a.levels a.N≤a.past

theorem testEnd (a : Sizes ℕ) (v : Valid a) :
    (layout a).panel+a.T*a.p≤a.past ∧ (layout a).unrotated+a.T*a.p≤a.past := by
  have pos := Nat.mul_le_mul_right (a.levels*(a.N*2)+a.T) v.phase
  rw [Nat.succ_mul] at pos
  have b : 6800*a.k+a.phase*(a.levels*(a.N*2)+a.T)+a.levels*(a.N*2)+a.T≤
      MachinePhysicalOffsets.highRaw a.k (a.last+1) a.levels a.N a.T := by
    unfold MachinePhysicalOffsets.highRaw; omega
  have bp := Nat.mul_le_mul_right a.p b
  rw [Nat.add_mul] at bp
  exact ⟨(show (layout a).panel+a.T*a.p≤a.rot+_ by change a.rot+_+_≤_; omega).trans v.rotEnd,
    (show (layout a).unrotated+a.T*a.p≤a.raw+_ by change a.raw+_+_≤_; omega).trans v.rawEnd⟩

def modelSizes {p X} (M : MachineGroupGraph.Model p X) (T : ℕ) (a : Sizes ℕ) :=
  a.p=p ∧ a.r=M.r ∧ a.m=M.m ∧ a.H=M.H ∧ a.J=M.J ∧ a.N=M.N ∧ a.T=T ∧ a.M=M.schedule.width ∧ a.levels=M.n

theorem afterInput (a : Sizes ℕ) : a.past≤(layout a).scalar := Nat.le_add_right _ _

end SeparatedGMM.MachinePhaseLayout
