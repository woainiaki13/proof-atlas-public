import SeparatedGMM.MachinePhysicalInput
import SeparatedGMM.MachineTapePrefix
import SeparatedGMM.MachineAffineHistory

/-! Only the affine/coarse prefix is preloaded into RAM. The fresh original
§8 pilot is contiguous on the same source tape and may be run directly by
the verified parameter-fit program, without a duplicate observation read. -/
noncomputable section
namespace SeparatedGMM.MachineStagedInput
open Machine MachineCompiler MachineTapeLayout MachineStreamOrder MachinePhysicalInput PhysicalLayout
variable {k d : ℕ} {Y : Type*} [MeasurableSpace Y]

abbrev O (k q : ℕ) := TapeLayout.nObs k q (GaussianTape.rejectCount k q)
abbrev B (A k R q : ℕ) := TapeLayout.nBits q (GaussianTape.rootCount A k R q)
def noise {n : ℕ} (A k d R q : ℕ) (hk : 0<k) (hd : 0<d) (h : History d n)
    (co : O k q≤n) (cb : B A k R q≤n) :=
  GaussianTape.output hk ⟨0,hd⟩ R (GaussianTape.rootCount A k R q) (GaussianTape.rejectCount k q) q
    (GaussianTape.eta q) (TapeLayout.layout k q (GaussianTape.rejectCount k q) (GaussianTape.rootCount A k R q) co cb h)

attribute [local irreducible] GaussianTape.output TapeLayout.layout

theorem source (L : Layout d Y) (A k R : ℕ) (hk : 0<k) (hd : 0<d)
    (tape : Tape d (L.raw+simSize A k d R L.scalars)) :
    let ob := O k L.scalars
    let bt := B A k R L.scalars
    physical L A k R hk hd (reorder L.raw ob bt (history tape)) =
      L.decode (MachineAffineBatch.rows tape ob L.raw (by change ob+L.raw≤L.raw+(ob+bt); omega),
        noise A k d R L.scalars hk hd (history tape) (by change ob≤L.raw+(ob+bt); omega)
          (by change bt≤L.raw+(ob+bt); omega)) := by
  intro ob bt
  apply congrArg L.decode; apply Prod.ext
  · funext i; exact observed L.raw ob bt (history tape) i
  · change TapeLayout.simulate _ _ _ _ _ _ _ _=_
    unfold TapeLayout.simulate noise
    rw [simLayout]

theorem noisePrefix {n m : ℕ} (A k d R q : ℕ) (hk : 0<k) (hd : 0<d)
    (tape : Tape d n) (cap : m≤n) (co : O k q≤m) (cb : B A k R q≤m) :
    noise A k d R q hk hd (history (MachineTapePrefix.take tape cap)) co cb =
      noise A k d R q hk hd (history tape) (co.trans cap) (cb.trans cap) := by
  unfold noise
  exact congrArg _ (MachineAffineHistory.prefixLayout cap co cb (history tape))

abbrev extended (L : Layout d Y) (N : ℕ) := PhysicalLayout.pair L (draws d N)

def readPhase (L : Layout d Y) (A k R : ℕ) (hk : 0<k) (hd : 0<d)
    (tape : Tape d (L.raw+simSize A k d R L.scalars)) :=
  physical L A k R hk hd (reorder L.raw (O k L.scalars) (B A k R L.scalars) (history tape))

/-- Splitting the §8 observations after the preloaded prefix gives exactly
the two factors evaluated by the statistical reader, on all samples and bits. -/
theorem parts (L : Layout d Y) (N A k R : ℕ) (hk : 0<k) (hd : 0<d)
    (tape : Tape d ((L.raw+N)+simSize A k d R L.scalars)) :
    let small := L.raw+simSize A k d R L.scalars
    let take := MachineTapePrefix.take tape (show small≤_ by dsimp only [small]; omega)
    let U := O k L.scalars
    readPhase (extended L N) A k R hk hd tape =
      (readPhase L A k R hk hd take,MachineAffineBatch.rows tape (U+L.raw) N
        (by change U+L.raw+N≤(L.raw+N)+(U+B A k R L.scalars); omega)) := by
  intro small take U
  unfold readPhase; rw [source,source]
  change ((extended L N).decode _) = _
  apply Prod.ext
  · apply congrArg L.decode; apply Prod.ext
    · rfl
    · funext i
      change noise _ _ _ _ _ _ _ (history tape) _ _ _ = noise _ _ _ _ _ _ _ (history take) _ _ _
      exact congrFun (noisePrefix A k d R L.scalars hk hd tape _ _ _).symm i
  · funext i
    change tape.observations ⟨U+(L.raw+i.val),_⟩ = tape.observations ⟨U+L.raw+i.val,_⟩
    exact congrArg tape.observations (Fin.ext (Nat.add_assoc ..).symm)

attribute [local irreducible] physical readPhase noise readBank

theorem prefixExec (L : Layout d Y) (N A k R : ℕ) (xs : List Bool) (hk : 0<k) (hd : 0<d)
    (hR : 0<R) (hA : 0<A) (tape : Tape d ((L.raw+N)+simSize A k d R L.scalars)) (s : State)
    (rd : s.ints 0=d) (rk : s.ints 1=k) (rR : s.ints 3=R) (rr : s.ints 5=L.raw)
    (rq : s.ints 6=L.scalars) (sc : s.samples=0) (bc : s.coins=0) :
    let out := readPhase (extended L N) A k R hk hd tape
    let U := O k L.scalars
    let V := B A k R L.scalars
    ∃ t c, Executes xs tape (load A) s t c ∧ c≤(MachineNormalGenerator.budget A).eval (fun i => s.ints i)+1000+((48+36*d)*L.raw+8) ∧
      readBank L t=out.1 ∧ t.samples=U+L.raw ∧ t.coins=V ∧ t.outputRev=s.outputRev ∧
      (∀ j<7,t.ints j=s.ints j) ∧ ∃ cap : t.samples+N≤(L.raw+N)+simSize A k d R L.scalars,
        MachineAffineBatch.rows tape t.samples N cap=out.2 := by
  intro out U V
  let small := L.raw+simSize A k d R L.scalars
  have le : small≤(L.raw+N)+simSize A k d R L.scalars := by dsimp only [small]; omega
  let src := MachineTapePrefix.take tape le
  obtain ⟨t,c,et,bnd,state,ts,tc,to_,ti⟩ := loadExec L xs A R hk hd hR hA src s rd rk rR rr rq sc bc
  have eq := parts L N A k R hk hd tape
  change out = (readPhase L A k R hk hd src,_) at eq
  have tg : t.samples=U+L.raw := ts
  have cap : t.samples+N≤(L.raw+N)+simSize A k d R L.scalars := by change _≤(L.raw+N)+(U+V); omega
  have named : readBank L t=readPhase L A k R hk hd src := by unfold readPhase; exact state
  refine ⟨t,c,MachineTapePrefix.execute xs tape le et,bnd,named.trans (congrArg Prod.fst eq).symm,ts,tc,to_,ti,cap,?_⟩
  rw [eq]
  funext i; exact congrArg tape.observations (Fin.ext (show t.samples+i.val=U+L.raw+i.val by rw [tg]))

end SeparatedGMM.MachineStagedInput
