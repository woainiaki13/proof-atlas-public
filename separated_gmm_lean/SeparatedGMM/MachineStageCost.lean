import SeparatedGMM.MachineTrainingStageABI

/-! All-history polynomial cost for the literal training stage, uniform in
the compact rank, depth, sample count, public width and workspace bases. -/
namespace SeparatedGMM.MachineTrainingStage
private structure Args where
  z : Layout
  r : ℕ
  h : ℕ
  j : ℕ
  N : ℕ
  M : ℕ
  sw : ℕ

private def tot (x : Args) := x.r+x.h+x.j+x.N+x.M+x.sw+x.z.A+x.z.U+1
private def Bounded (f : Args → ℕ) := ∃ b e : ℕ, ∀ x, f x≤b*(tot x)^e
private theorem oneTot (x : Args) : 1≤tot x := by unfold tot; omega
private theorem atom {f : Args → ℕ} (ok : ∀ x,f x≤tot x) : Bounded f := ⟨1,1,by simpa using ok⟩
private theorem constBound (a : ℕ) : Bounded (fun _=>a) := ⟨a,0,by simp⟩
private theorem addBound {f g : Args → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun x=>f x+g x) := by
  obtain ⟨b,e,hb⟩ := hf; obtain ⟨c,t,hc⟩ := hg
  refine ⟨b+c,max e t,fun x=>?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hb x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (oneTot x) (le_max_left ..))))
    ((hc x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (oneTot x) (le_max_right ..))))
private theorem mulBound {f g : Args → ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun x=>f x*g x) := by
  obtain ⟨b,e,hb⟩ := hf; obtain ⟨c,t,hc⟩ := hg
  refine ⟨b*c,e+t,fun x=>?_⟩
  calc _ ≤ _ := Nat.mul_le_mul (hb x) (hc x)
       _ = _ := by rw [pow_add]; ring
private theorem subBound {f g : Args → ℕ} (hf : Bounded f) : Bounded (fun x=>f x-g x) := by
  obtain ⟨b,e,h⟩ := hf; exact ⟨b,e,fun x=>(Nat.sub_le ..).trans (h x)⟩
private theorem jacobiBound {q a u l : Args → ℕ} (hq : Bounded q) (ha : Bounded a) (hu : Bounded u) (hl : Bounded l) :
    Bounded (fun x=>MachineJacobiTraining.cap (q x) (a x) (u x) (l x)) := by
  obtain ⟨B,e,h⟩ := MachineJacobiTraining.costPolynomial
  obtain ⟨D,p,bd⟩ := addBound (addBound (addBound (addBound hq ha) hu) hl) (constBound 1)
  refine ⟨B*D^e,p*e,fun x=>?_⟩
  have le := (h (q x) (a x) (u x) (l x)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (bd x) e))
  simpa only [mul_pow,←pow_mul,Nat.mul_assoc] using le

private structure Term where
  eval : Args → ℕ
  bounded : Bounded eval

private def lit (a : ℕ) : Term := ⟨fun _=>a,constBound a⟩
private instance (n : ℕ) : OfNat Term n := ⟨lit n⟩
private instance : Add Term := ⟨fun a b=>⟨fun i=>a.eval i+b.eval i,addBound a.bounded b.bounded⟩⟩
private instance : Mul Term := ⟨fun a b=>⟨fun i=>a.eval i*b.eval i,mulBound a.bounded b.bounded⟩⟩
private instance : Sub Term := ⟨fun a b=>⟨fun i=>a.eval i-b.eval i,subBound a.bounded⟩⟩

theorem capPolynomial : ∃ b e : ℕ, ∀ (z : Layout) r h j N M sw,
    cap z r h j N M sw ≤ b*(r+h+j+N+M+sw+z.A+z.U+1)^e := by
  let r : Term := ⟨Args.r,atom (by intro x; unfold tot; omega)⟩
  let h : Term := ⟨Args.h,atom (by intro x; unfold tot; omega)⟩
  let j : Term := ⟨Args.j,atom (by intro x; unfold tot; omega)⟩
  let N : Term := ⟨Args.N,atom (by intro x; unfold tot; omega)⟩
  let M : Term := ⟨Args.M,atom (by intro x; unfold tot; omega)⟩
  have hs : Bounded Args.sw := atom (by intro x; unfold tot; omega)
  have hA : Bounded (fun x=>x.z.A) := atom (by intro x; unfold tot; omega)
  have hU : Bounded (fun x=>x.z.U) := atom (by intro x; unfold tot; omega)
  let K := M+1
  let q := r*h
  let solver : Term := ⟨_,jacobiBound q.bounded hA hU hs⟩
  let words := K*(2*(r*K))
  let plane (cost n : Term) := 136+((cost+120)*n+8)+40
  let columns := ((lit MachineTensorCell.cost+88)*K+96)*r+104
  let level := (columns+24)*K+32
  let evaluation := 104+(112*K+56)+((level+24)*j+8)
  let lift := evaluation+64+((plane (lit (MachineBilinearCell.cost MachineBilinearCell.tensor)) h+24)*r+8)
  let gram := 2*((lit MachineTensorNorm.stepCost+24)*q+144)+104+
    ((plane (lit (MachineBilinearCell.cost MachineBilinearCell.gram)) q+24)*q+8)
  let batch := 104+(16+2*(16+lift)+gram)+64*(2*r)
  let zero := ((40+32*q)*q+24)+(32*(q*q)+16)+(8+(40*(2*(q*q))+8))
  let span := 2*q
  let diag := 2*(q+1)
  let perColumn := 72+((32*span+104)*h+8)+16+(32*(2*(K-h))+16)
  let writeCol := 48+((perColumn+24)*r+8)+8
  let scan := writeCol+72+32*diag
  let packed := 40*words+48+56+((32*diag+88)*q+8)+(scan*q+32)
  let whole := (40+32*h)*r+32*r+3000+32*q+96*(K+h+1)+zero+batch*N+solver+packed+100*words+(40+32*h)*r
  have total : Bounded (fun x=>cap x.z x.r x.h x.j x.N x.M x.sw) := whole.bounded
  obtain ⟨b,e,he⟩ := total
  exact ⟨b,e,fun z r h j N M sw=>he ⟨z,r,h,j,N,M,sw⟩⟩

end SeparatedGMM.MachineTrainingStage
