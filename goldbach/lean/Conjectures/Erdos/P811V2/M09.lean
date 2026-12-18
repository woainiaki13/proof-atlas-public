import Conjectures.Erdos.P811V2.M07
import Conjectures.Erdos.P811V2.M01
import Conjectures.Erdos.P811V2.M02
import Conjectures.Erdos.P811V2.M03
import Conjectures.Erdos.P811V2.M04
import Conjectures.Erdos.P811V2.M05
import Conjectures.Erdos.P811V2.M08
import Conjectures.Erdos.P811V2.Digits01
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Conjectures.Erdos.P811V2.M63
section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open MeasureTheory Filter
open bY eD dD eW d5
open jG cP bF Rg BK
namespace qu
def cross: Nat:= 26862
def points: List (List Col):= [[0,0,0],[0,0,2],[0,0,3],[0,0,4],[0,1,2],[0,1,3],[0,1,4],[0,5,2],[0,5,3],[0,5,4],[1,0,2],[1,0,3],[1,0,4],[1,1,1],[1,1,2],[1,1,3],[1,1,4],[1,5,2],[1,5,3],[1,5,4],[2,2,0],[2,2,1],[2,2,2],[2,2,5],[2,3,0],[2,3,1],[2,3,5],[2,4,0],[2,4,1],[2,4,5],[3,2,0],[3,2,1],[3,2,5],[3,3,0],[3,3,1],[3,3,3],[3,3,5],[3,4,0],[3,4,1],[3,4,5],[4,2,0],[4,2,1],[4,2,5],[4,3,0],[4,3,1],[4,3,5],[4,4,0],[4,4,1],[4,4,4],[4,4,5],[5,0,2],[5,0,3],[5,0,4],[5,1,2],[5,1,3],[5,1,4],[5,5,2],[5,5,3],[5,5,4],[5,5,5]]
def rH (u v: Nat): Data:= ⟨u,v,points,5905⟩
def wide: Data:= rH cross cross
lemma aCn : ∀ u v,(rH u v).pts.length= 60:= by
  intro u v
  rfl
lemma dRx: wP wide:= by unfold wP; decide +kernel
lemma eAm: triple wide (0: Fin 60)= fun _=> 0:= by
  funext i
  fin_cases i <;> rfl
lemma bx6 {u: Nat} (hu: kT u cross) {a b: Col}
    (h: cP.adj u a b= true): cP.adj cross a b= true:= by
  have h' := Bool.and_eq_true_iff.mp h
  have he:= congrArg (fun z: Nat=> z.testBit (sP a.val b.val)) hu
  simp only [Nat.testBit_and,h'.2,Bool.true_and] at he
  exact Bool.and_eq_true_iff.mpr ⟨h'.1,he⟩
lemma esI {ν: Measure (Profile 3)} {s: Finset (Words 2)}
    {p: Profile 3} (entry: gT ν s rE true p)
    {u v: Nat} (hm: b9 s 0 1= 5905)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (bu: kT u cross) (bv: kT v cross) :
    Shape (rH u v) (support p):= by
  apply a63 entry hm hu hv
  intro a b c h
  have hwide: cC7 wide a b c= true:= by
    simp only [cC7,Bool.and_eq_true_iff] at h ⊢
    refine ⟨⟨⟨h.1.1.1,h.1.1.2⟩,?_⟩,?_⟩
    · rw [Bool.or_eq_true]
      have h02:= h.1.2
      rw [Bool.or_eq_true] at h02
      exact h02.imp id (bx6 bu)
    · rw [Bool.or_eq_true]
      have h12:= h.2
      rw [Bool.or_eq_true] at h12
      exact h12.imp id (bx6 bv)
  exact dRx a b c hwide
lemma dtO {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (hcap: iE μ kC) {s: Finset (Words 2)} {p: Profile 3}
    (entry: gT (c7 μ 3) s rE true p)
    (hzero: (fun _=> (0: Col)) ∈ support p) :
    ∃ z: Col→ Profile 4, ∀ k,iW (support (z k)) (support p) ∧
      og μ keyOf (tracked kC Mj) (z k) ∧
      Fin.snoc (fun _=> (0: Col)) k ∈ support (z k):= by
  have h (k: Col) : ∃ z: Profile 4,iW (support z) (support p) ∧
      og μ keyOf (tracked kC Mj) z ∧
      Fin.snoc (fun _=> (0: Col)) k ∈ support z:= by
    obtain ⟨z,he,hp,hgood⟩ :=
      Jh laws (wY hcap) entry.live hzero k
    exact ⟨z,he,hgood,hp⟩
  exact ⟨fun k=> Classical.choose (h k),fun k=> Classical.choose_spec (h k)⟩
def a62 (a b: Nat): Bool:= a == 0 && b == 1
def safe: wC wide→ Bool
  | .low (.anchor a b _)=> a62 a b
  | .low (.noRainbow a b _ _)=> a62 a b
  | .require (.req (.edge a b _))=> a62 a b
  | .picked=> false
  | _=> true
def bfM (u v: Nat): wC wide→ wC (rH u v)
  | .low r => .low r
  | .require r => .require r
  | .mix a j same => .mix a j same
  | .footBase i k => .footBase i k
  | .forbidden a es => .forbidden a es
  | .twoFoot i j k l => .twoFoot i j k l
  | .picked => .picked
lemma dHw (u v: Nat) (r: wC wide) :
    (bfM u v r).clause none= r.clause none:= by
  cases r with
  | low r=> cases r <;> rfl
  | require r =>
    cases r with
    | mix b=> rfl
    | req r=> cases r <;> rfl
  | mix a j same=> rfl
  | footBase i k=> rfl
  | forbidden a es=> rfl
  | twoFoot i j k l=> rfl
  | picked=> rfl
private lemma avM {a b: Nat} (h: a62 a b= true) :
    a= 0∧ b= 1:= by
  simpa [a62] using h
lemma euA (u v: Nat) (r: wC wide)
    (hr: safe r= true) (h: r.ok none= true) :
    (bfM u v r).ok none= true:= by
  cases r with
  | low r =>
    cases r with
    | anchor a b e =>
      have h' : a62 a b= true:= hr
      obtain ⟨rfl,rfl⟩ := avM h'
      exact h
    | noRainbow a b e f =>
      have h' : a62 a b= true:= hr
      obtain ⟨rfl,rfl⟩ := avM h'
      exact h
    | project=> exact h
    | colored=> exact h
    | linkPos=> exact h
    | matchPos=> exact h
    | matchWitness=> exact h
    | balanceCut=> exact h
  | require r =>
    cases r with
    | mix=> exact h
    | req r =>
      cases r with
      | coordinate=> exact h
      | edge a b e =>
        have h' : a62 a b= true:= hr
        obtain ⟨ha,hb⟩ := avM h'
        have ea: a= 0:= Fin.ext ha
        have eb: b= 1:= Fin.ext hb
        subst a
        subst b
        exact h
  | mix=> exact h
  | footBase=> exact h
  | forbidden=> exact h
  | twoFoot=> exact h
  | picked=> cases hr
lemma dG6 {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    {z: Profile 4} {u v: Nat}
    (entry: gT (c7 μ 3) s rE true p)
    (shape: Shape (rH u v) (support p))
    (exts: iW (support z) (support p))
    (acc: og μ keyOf (tracked kC Mj) z)
    (r: wC wide) (hr: safe r= true) (h: r.ok none= true) :
    bF.pU (kB (rH u v) (support z) (plan (rH u v)).roles)
      (r.clause none):= by
  rw [← dHw u v r]
  exact wC.sound entry shape exts acc (fun _ h=> by cases h)
    (bfM u v r) (euA u v r hr h)
def bwo (k: Col) (i: Nat): Nat:= if i≤ 60 then i else i+ 1000*k.val
def shiftLit (k: Col) (a: Lit): Lit:= (bwo k a.1,a.2)
def aNg (u v: Nat) (j: Bool): Nat:= if j then v else u
def aat (j: Bool) (e: Nat): Nat:= 820+ (if j then 15 else 0)+ e
noncomputable def localValue (u v: Nat) (z: Profile 4) (i: Nat): Bool :=
  if i< 820 then
    kB (rH u v) (support z) (plan (rH u v)).roles i
  else if i< 835 then u.testBit (i-820)
  else v.testBit (i-835)
noncomputable def a5K (u v: Nat) (s: Finset (Words 3)) (z: Col→ Profile 4)
    (i: Nat): Bool :=
  if i≤ 60 then mJ (rH u v) s i
  else localValue u v (z ⟨Nat.mod (i/1000) 6,Nat.mod_lt _ (by decide)⟩) (i % 1000)
private lemma ayM (u v: Nat) (z: Profile 4) {i: Nat} (hi: i< 820) :
    localValue u v z i =
      kB (rH u v) (support z) (plan (rH u v)).roles i:= by
  simp only [localValue,hi,ite_true]
lemma aGD (u v: Nat) (z: Profile 4) (j: Bool) (e: Fin 15) :
    localValue u v z (aat j e)= (aNg u v j).testBit e.val:= by
  have hb:= e.isLt
  cases j
  · change localValue u v z (820+ e.val)= u.testBit e.val
    have h0 : ¬820+ e.val< 820:= by omega
    have h1: 820+ e.val< 835:= by omega
    have h2: 820+ e.val - 820= e.val:= by omega
    simp only [localValue,h0,h1,ite_false,ite_true,h2]
  · change localValue u v z (835+ e.val)= v.testBit e.val
    have h0 : ¬835+ e.val< 820:= by omega
    have h1 : ¬835+ e.val< 835:= by omega
    have h2: 835+ e.val - 835= e.val:= by omega
    simp only [localValue,h0,h1,ite_false,h2]
lemma cke {u v: Nat} {s: Finset (Words 3)} {z: Profile 4}
    (exts: iW (support z) s) {i: Nat} (hi: 0< i) (hn: i≤ 60) :
    mJ (rH u v) s i= localValue u v z i:= by
  let d:= rH u v
  have hidx: i-1< d.pts.length:= by
    change i-1< (rH u v).pts.length
    rw [aCn]
    omega
  let a: Fin d.pts.length:= ⟨i-1,hidx⟩
  have he: base a= i:= by
    change i-1+1= i
    omega
  rw [ayM u v z (by omega),← he]
  have hr:= w8 d s a
  have hz:= abI (d:= d) exts a ((plan d).base a)
  have hiff:= hr.trans hz.symm
  change mJ d s (base a)= kB d (support z) (plan d).roles (base a)
  cases h₀: mJ d s (base a) <;>
    cases h₁: kB d (support z) (plan d).roles (base a) <;>
    simp_all
lemma dTR {u v: Nat} {s: Finset (Words 3)} {z: Col→ Profile 4}
    (exts : ∀ k,iW (support (z k)) s)
    (k: Col) {i: Nat} (hi: 0< i∧ i< 1000) :
    a5K u v s z (bwo k i)= localValue u v (z k) i:= by
  by_cases h: i≤ 60
  · rw [bwo,ite_eq_left h,a5K,ite_eq_left h]
    exact cke (exts k) hi.1 h
  · have hlarge : ¬i+ 1000*k.val≤ 60:= by omega
    have hdiv: (i+ 1000*k.val) / 1000= k.val:= by omega
    have hmod: (i+ 1000*k.val) % 1000= i:= by omega
    simp only [bwo,h,ite_false,a5K,hlarge,hdiv,hmod]
    have hk : (⟨Nat.mod k.val 6,Nat.mod_lt _ (by decide)⟩: Col)= k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hk]
lemma dI1 {u v: Nat} {s: Finset (Words 3)} {z: Col→ Profile 4}
    (exts : ∀ k,iW (support (z k)) s)
    {k: Col} {c: Clause}
    (hbound : ∀ l ∈ c,0< l.1∧ l.1< 1000)
    (hc: bF.pU (localValue u v (z k)) c) :
    bF.pU (a5K u v s z) (c.map (shiftLit k)):= by
  obtain ⟨l,hl,hv⟩ := hc
  refine ⟨shiftLit k l,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  change a5K u v s z (bwo k l.1)= l.2
  rw [dTR exts k (hbound l hl)]
  exact hv
def a8M (j: Bool): Fin 3:= if j then 1 else 0
def euG (u v: Nat): Fin ((rH u v).pts.length):= ⟨0,by rw [aCn]; decide⟩
lemma eiM {p: Profile 3} {u v: Nat}
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (j: Bool): b9 (support p) (a8M j) 2= aNg u v j:= by
  cases j
  · exact hu
  · exact hv
lemma e4B {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    {z: Profile 4} {u v: Nat}
    (entry: gT (c7 μ 3) s rE true p)
    (shape: Shape (rH u v) (support p))
    (exts: iW (support z) (support p))
    (acc: og μ keyOf (tracked kC Mj) z)
    (r: wC wide) (hr: safe r= true) (hok: r.ok none= true)
    (hbound : ∀ l ∈ r.clause none,l.1< 820) :
    bF.pU (localValue u v z) (r.clause none):= by
  obtain ⟨l,hl,hval⟩ := dG6 entry shape exts acc r hr hok
  refine ⟨l,hl,?_⟩
  change localValue u v z l.1= l.2
  rw [ayM u v z (hbound l hl)]
  exact hval
lemma eod {p: Profile 3} {z: Profile 4} {u v: Nat}
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (exts: iW (support z) (support p))
    (j: Bool) (i: Fin 60) (e: Fin 15)
    (hne: triple wide i (a8M j) ≠ triple wide i 2)
    (hedge: jB (triple wide i (a8M j)) (triple wide i 2)= e.val) :
    bF.pU (localValue u v z) (before (base i) [aat j e]):= by
  apply Fe
  intro hb
  let d:= rH u v
  let i' : Fin d.pts.length:= i
  have hlt: base i< 820:= by
    have hi:= i.isLt
    unfold base
    omega
  rw [ayM u v z hlt] at hb
  have hm: triple d i' ∈ support p:= (abI exts i' ((plan d).base i')).mp hb
  have had:= (gP (support p) (a8M j) 2
      (triple wide i (a8M j)) (triple wide i 2)).mpr
    ⟨hne,Or.inl ⟨triple d i',hm,rfl,rfl⟩⟩
  rw [eiM hu hv j] at had
  have hbit:= (Bool.and_eq_true_iff.mp had).2
  rw [hedge] at hbit
  refine ⟨aat j e,by simp,?_⟩
  rw [aGD]
  exact hbit
def ajl (j: Bool) (es: List (Fin 15)): Clause :=
  es.map fun (e: Fin 15)=> (aat j e.val,false)
lemma euw {z: Profile 4} {u v: Nat} (j: Bool)
    (hu: u ∈ kC) (hv: v ∈ kC) (es: List (Fin 15))
    (hban: gX.Cover.oQ.testBit (dW (es.map Fin.val))= false) :
    bF.pU (localValue u v z) (ajl j es):= by
  classical
  have hupper: aNg u v j ∈ kC:= by
    cases j
    · exact hu
    · exact hv
  have hex : ∃ e ∈ es,(aNg u v j).testBit e.val= false:= by
    by_contra hn
    have hmem: dW (es.map Fin.val) ∈ kC:= by
      apply (r8 _) _ _ ((l7 _ _).mpr ?_) hupper
      intro e he
      obtain ⟨f,hf,hfe⟩ := List.mem_map.mp ((Gk _ _).mp he)
      rw [← hfe]
      cases hp: (aNg u v j).testBit f.val
      · exact False.elim (hn ⟨f,hf,hp⟩)
      · rfl
    exact Bool.noConfusion ((adV hmem).symm.trans hban)
  obtain ⟨e,he,hbit⟩ := hex
  have hm: (aat j e.val,false) ∈ ajl j es:= by
    unfold ajl
    exact List.mem_map_of_mem (f:= fun k: Fin 15=> (aat j k.val,false)) he
  refine ⟨(aat j e.val,false),hm,?_⟩
  change localValue u v z (aat j e)= false
  rw [aGD]
  exact hbit
def aKN (j: Bool) (e f g: Fin 15): Clause :=
  [(link wide (a8M j) e,false),(link wide 2 f,false),(aat j g,false)]
private lemma eoc (a: Fin 3) (e: Fin 15): link wide a e< 820:= by
  have ha:= a.isLt
  have he:= e.isLt
  unfold link wide
  rw [aCn]
  omega
private lemma dwi (u v: Nat) (z: Profile 4) (a: Fin 3) (e: Fin 15) :
    localValue u v z (link wide a e) =
      r5 (rH u v) (encoded (rH u v) (support z))
        (link (rH u v) a e):= by
  rw [ayM u v z (eoc a e)]
  exact aKR ((plan (rH u v)).link a e)
lemma dJA {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    {z: Profile 4} {u v: Nat}
    (_entry: gT (c7 μ 3) s rE true p)
    (shape: Shape (rH u v) (support p))
    (exts: iW (support z) (support p))
    (acc: og μ keyOf (tracked kC Mj) z)
    (j: Bool) (e f g: Fin 15) (hsep: separated e.val f.val g.val= true) :
    bF.pU (localValue u v z) (aKN j e f g):= by
  let a:= a8M j
  cases h₁: localValue u v z (link wide a e)
  · exact ⟨(link wide a e,false),by simp [aKN,a],h₁⟩
  cases h₂: localValue u v z (link wide 2 f)
  · exact ⟨(link wide 2 f,false),by simp [aKN],h₂⟩
  cases h₃: localValue u v z (aat j g)
  · exact ⟨(aat j g,false),by simp [aKN],h₃⟩
  rw [aGD] at h₃
  have ha: a.val< 2:= by cases j <;> decide
  have hg: JO (rH u v) a 2 g= true:= by
    cases j <;> simpa [a,a8M,JO,cP.e4,aNg,rH] using h₃
  have hconf: conflict (rH u v) a 2 e f= true:= by
    simp only [conflict,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨⟨⟨⟨a.isLt,by decide⟩,e.isLt⟩,f.isLt⟩,
      ⟨ha,List.any_eq_true.mpr ⟨g,by simp,Bool.and_eq_true_iff.mpr ⟨hsep,hg⟩⟩⟩⟩
  have hp:= NW (ayA shape exts rfl acc.1 (fun σ=> (acc.2.2.1 σ).1))
  rw [dwi u v z a e] at h₁
  have h₂' := (dwi u v z 2 f).symm.trans h₂
  exact False.elim (hp.noRainbow _ _ _ _ hconf ⟨h₁,h₂'⟩)
lemma dT7 {z: Profile 4} {u v: Nat} {k: Col}
    (h: Fin.snoc (fun _=> (0: Col)) k ∈ support z) :
    bF.pU (localValue u v z) [(foot wide 0 k.val,true)]:= by
  refine ⟨(foot wide 0 k.val,true),by simp,?_⟩
  have hk:= k.isLt
  have hlt: foot wide 0 k.val< 820:= by
    unfold foot wide
    rw [aCn]
    omega
  change localValue u v z (foot wide 0 k.val)= true
  rw [ayM u v z hlt]
  let i:= euG u v
  change kB (rH u v) (support z) (plan (rH u v)).roles
    (foot (rH u v) i k)= true
  rw [BW i k ((plan (rH u v)).foot i k)]
  apply (zV (rH u v) (support z) i k).mpr
  have hzero: triple (rH u v) i= fun _=> 0:= eAm
  simpa only [hzero] using h
inductive Yr where
  | static (r: wC wide)
  | rootLink (j: Bool) (i: Fin 60) (e: Fin 15)
  | rootCap (j: Bool) (es: List (Fin 15))
  | dynamic (j: Bool) (e f g: Fin 15)
  | anchor
def Yr.clause (k: Col): Yr→ Clause
  | .static r=> r.clause none
  | .rootLink j i e=> before (base i) [aat j e]
  | .rootCap j es=> ajl j es
  | .dynamic j e f g=> aKN j e f g
  | .anchor=> [(foot wide 0 k.val,true)]
def Yr.ok: Yr→ Bool
  | .static r=> safe r && r.ok none && (r.clause none).all (fun l=> decide (l.1< 820))
  | .rootLink j i e=> decide (triple wide i (a8M j) ≠ triple wide i 2) &&
      decide (jB (triple wide i (a8M j)) (triple wide i 2)= e.val)
  | .rootCap _ es => !(gX.Cover.oQ.testBit (dW (es.map Fin.val)))
  | .dynamic _ e f g=> separated e.val f.val g.val
  | .anchor=> true
structure Tagged where
  k: Col
  byHint: Yr
def Tagged.checked (r: Tagged) (c: Clause): Bool :=
  r.byHint.ok &&
    (r.byHint.clause r.k).all (fun l=> decide (0< l.1∧ l.1< 1000)) &&
    decide ((r.byHint.clause r.k).map (shiftLit r.k)= c)
lemma dHZ {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    {z: Profile 4} {u v: Nat}
    (entry: gT (c7 μ 3) s rE true p)
    (shape: Shape (rH u v) (support p))
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (hcu: u ∈ kC) (hcv: v ∈ kC)
    (exts: iW (support z) (support p))
    (acc: og μ keyOf (tracked kC Mj) z)
    (k: Col) (hAnchor: Fin.snoc (fun _=> (0: Col)) k ∈ support z)
    (r: Yr) (hr: r.ok= true) :
    bF.pU (localValue u v z) (r.clause k):= by
  cases r with
  | static r =>
    simp only [Yr.ok,Bool.and_eq_true_iff] at hr
    exact e4B entry shape exts acc r hr.1.1 hr.1.2
      (fun a ha=> of_decide_eq_true (List.all_eq_true.mp hr.2 a ha))
  | rootLink j i e =>
    have h:= Bool.and_eq_true_iff.mp hr
    exact eod hu hv exts j i e (of_decide_eq_true h.1) (of_decide_eq_true h.2)
  | rootCap j es =>
    have hb: gX.Cover.oQ.testBit (dW (es.map Fin.val))= false:= by
      cases h: gX.Cover.oQ.testBit (dW (es.map Fin.val))
      · rfl
      · simp [Yr.ok,h] at hr
    exact euw j hcu hcv es hb
  | dynamic j e f g =>
    exact dJA entry shape exts acc j e f g hr
  | anchor=> exact dT7 hAnchor
lemma dpZ {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    {z: Col→ Profile 4} {u v: Nat}
    (entry: gT (c7 μ 3) s rE true p)
    (shape: Shape (rH u v) (support p))
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (hcu: u ∈ kC) (hcv: v ∈ kC)
    (exts : ∀ k,iW (support (z k)) (support p) ∧
      og μ keyOf (tracked kC Mj) (z k) ∧
      Fin.snoc (fun _=> (0: Col)) k ∈ support (z k))
    (r: Tagged) {c: Clause} (hr: r.checked c= true) :
    bF.pU (a5K u v (support p) z) c:= by
  simp only [Tagged.checked,Bool.and_eq_true_iff] at hr
  rw [← of_decide_eq_true hr.2]
  have hd:= exts r.k
  apply dI1 (fun k=> (exts k).1)
  · exact fun l hl=> of_decide_eq_true (List.all_eq_true.mp hr.1.2 l hl)
  · exact dHZ entry shape hu hv hcu hcv hd.1 hd.2.1 r.k hd.2.2 _ hr.1.1
lemma aGF {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (hcap: iE μ kC)
    {s: Finset (Words 2)} {p: Profile 3}
    (entry: gT (c7 μ 3) s rE true p)
    {u v: Nat} (hm: b9 s 0 1= 5905)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (hcu: u ∈ kC) (hcv: v ∈ kC)
    (bu: kT u cross) (bv: kT v cross)
    {f: Gh} (checked : ∀ c ∈ f, ∃ r: Tagged,r.checked c= true)
    (replay : ∀ w: Nat→ Bool,Sat w f→ False) :
    (fun _=> (0: Col)) ∉ support p:= by
  intro hzero
  obtain ⟨z,hz⟩ := dtO laws hcap entry hzero
  have shape:= esI entry hm hu hv bu bv
  refine replay (a5K u v (support p) z) ?_
  intro c hc
  obtain ⟨r,hr⟩ := checked c hc
  exact dpZ entry shape hu hv hcu hcv hz r hr
end qu
end
section
namespace kP
structure Mask where
  yes: Nat
  no: Nat
def Mask.empty (a: Mask): Bool:= (a.yes ||| a.no) == 0
def Mask.merge (a b: Mask): Mask:= ⟨a.yes ||| b.yes,a.no ||| b.no⟩
def without (a b: Nat): Nat:= a ^^^ (a &&& b)
def Mask.pure (a: Mask): Mask:= ⟨without a.yes a.no,without a.no a.yes⟩
def Holds (v: Nat→ Bool) (c: Mask): Prop :=
  ∃ i,(c.yes.testBit i= true∧ v i= true)∨ (c.no.testBit i= true∧ v i= false)
def Models (v: Nat→ Bool) (cs: List Mask): Prop := ∀ c ∈ cs,Holds v c
def Yq (v: Nat→ Bool) (a: Mask): Prop :=
  (∀ i,a.yes.testBit i= true→ v i= true)∧ (∀ i,a.no.testBit i= true→ v i= false)
def restrict (a c: Mask): Option Mask :=
  if (a.yes &&& c.yes != 0) || (a.no &&& c.no != 0) then none
  else some ⟨without c.yes a.no,without c.no a.yes⟩
def Yp (a: Mask) (cs: List Mask): List Mask :=
  cs.foldl (fun acc c=> match restrict a c with
    | none=> acc
    | some reduced=> reduced :: acc) []
def Mask.isUnit (c: Mask): Bool :=
  let active:= c.yes ||| c.no
  (active != 0 && (active &&& (active - 1)) == 0) && (c.yes == 0 || c.no == 0)
structure Scan where
  units: Mask
  signs: Mask
  conflict: Bool
def record (acc: Scan) (c: Mask): Scan :=
  ⟨if c.isUnit then acc.units.merge c else acc.units,
    acc.signs.merge c,acc.conflict || c.empty⟩
def scan (cs: List Mask): Scan:= cs.foldl record ⟨⟨0,0⟩,⟨0,0⟩,false⟩
def propagate (cs: List Mask) (a: Mask) (fuel: Nat): Option (List Mask) :=
  if a.yes &&& a.no != 0 then none
  else
    let reduced:= if a.empty then cs else Yp a cs
    let summary:= scan reduced
    if summary.conflict then none
    else match fuel with
    | 0=> some reduced
    | n+ 1 =>
      let next:= if summary.units.empty then summary.signs.pure else summary.units
      if next.empty then some reduced
      else propagate reduced next n
def take (width tape: Nat): Nat:= tape &&& ((1 <<< width) - 1)
def walk (width: Nat) (cs: List Mask) (a: Mask) (tape: Nat) :
    Nat→ Option Nat
  | 0=> none
  | n+ 1 =>
    let pivot:= take width tape
    match propagate cs a 1024 with
    | none=> if pivot == 0 then some (tape >>> width) else none
    | some reduced =>
      if pivot == 0 then none
      else
        let bit:= 1 <<< pivot
        match walk width reduced ⟨bit,0⟩ (tape >>> width) n with
        | none=> none
        | some rest=> walk width reduced ⟨0,bit⟩ rest n
def check (width: Nat) (cs: List Mask) (a: Mask) (tape: Nat): Bool :=
  walk width cs a tape 1024 == some 0
lemma abQ (a b i: Nat) :
    (without a b).testBit i= (a.testBit i && !b.testBit i):= by
  simp only [without,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide
lemma empty_false {v: Nat→ Bool} {c: Mask} (empty: c.empty= true) :
    ¬ Holds v c:= by
  rcases c with ⟨p,n⟩
  simp only [Mask.empty,beq_iff_eq] at empty
  intro ⟨i,hi⟩
  have bitEq:= congrArg (fun a: Nat=> a.testBit i) empty
  simp only [Nat.testBit_or,Nat.zero_testBit,Bool.or_eq_false_iff] at bitEq
  rcases hi with hp | hn
  · simp [bitEq.1] at hp
  · simp [bitEq.2] at hn
lemma eGf {v: Nat→ Bool} {a: Mask} (h: a.empty= true): Yq v a:= by
  have zero: a.yes ||| a.no= 0:= beq_iff_eq.mp h
  constructor <;> intro i hi
  · have eq:= congrArg (fun a: Nat=> a.testBit i) zero
    simp [Nat.testBit_or,hi] at eq
  · have eq:= congrArg (fun a: Nat=> a.testBit i) zero
    simp [Nat.testBit_or,hi] at eq
lemma dEK {v: Nat→ Bool} {a c d: Mask}
    (ha: Yq v a) (hc: Holds v c) (h: restrict a c= some d) :
    Holds v d:= by
  unfold restrict at h
  split at h
  · contradiction
  · cases h
    obtain ⟨i,hi⟩ := hc
    refine ⟨i, ?_⟩
    rcases hi with ⟨hp,hv⟩ | ⟨hn,hv⟩
    · have zero: a.no.testBit i= false:= by
        cases hb: a.no.testBit i
        · rfl
        · have hv' := ha.2 _ hb
          simp [hv] at hv'
      exact Or.inl ⟨by simp [abQ,hp,zero],hv⟩
    · have zero: a.yes.testBit i= false:= by
        cases hb: a.yes.testBit i
        · rfl
        · have hv' := ha.1 _ hb
          simp [hv] at hv'
      exact Or.inr ⟨by simp [abQ,hn,zero],hv⟩
lemma cft {v: Nat→ Bool} {a: Mask} {cs: List Mask}
    (ha: Yq v a) (hc: Models v cs): Models v (Yp a cs):= by
  have go (xs acc: List Mask) (hxs: Models v xs) (hacc: Models v acc) :
      Models v (xs.foldl (fun acc c=> match restrict a c with
        | none=> acc
        | some reduced=> reduced :: acc) acc):= by
    induction xs generalizing acc with
    | nil=> exact hacc
    | cons c tail ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun d hd=> hxs d (List.mem_cons_of_mem c hd))
      cases eq: restrict a c with
      | none=> exact hacc
      | some d =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact dEK ha (hxs c (List.mem_cons_self ..)) eq
        · exact hacc x hx
  exact go cs [] hc (by simp [Models])
lemma elI {v: Nat→ Bool} {c: Mask} (h: c.isUnit= true) (hc: Holds v c) :
    Yq v c:= by
  have ht:= Bool.and_eq_true_iff.mp h
  have checked: (c.yes ||| c.no) ≠ 0 ∧
      (c.yes ||| c.no) &&& ((c.yes ||| c.no) - 1)= 0:= by
    simpa using ht.1
  obtain ⟨j,power⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp checked
  have unique (i: Nat) (hi: c.yes.testBit i= true∨ c.no.testBit i= true): j= i:= by
    have eq:= congrArg (fun a: Nat=> a.testBit i) power
    rcases hi with hp | hn
    · simpa [Nat.testBit_or,hp,Nat.testBit_two_pow] using eq.symm
    · simpa [Nat.testBit_or,hn,Nat.testBit_two_pow] using eq.symm
  have hz: c.yes= 0∨ c.no= 0:= by simpa using ht.2
  obtain ⟨k,hk⟩ := hc
  have hkj: j= k:= unique k (hk.elim (fun e=> Or.inl e.1) (fun e=> Or.inr e.1))
  subst k
  constructor <;> intro i hi
  · have e:= unique i (Or.inl hi)
    subst i
    rcases hk with hp | hn
    · exact hp.2
    · exfalso
      rcases hz with hz | hz
      · rw [hz,Nat.zero_testBit] at hi
        contradiction
      · have h:= hn.1
        rw [hz,Nat.zero_testBit] at h
        contradiction
  · have e:= unique i (Or.inr hi)
    subst i
    rcases hk with hp | hn
    · exfalso
      rcases hz with hz | hz
      · have h:= hp.1
        rw [hz,Nat.zero_testBit] at h
        contradiction
      · rw [hz,Nat.zero_testBit] at hi
        contradiction
    · exact hn.2
def Covers (a c: Mask): Prop :=
  (∀ i,c.yes.testBit i= true→ a.yes.testBit i= true) ∧
  (∀ i,c.no.testBit i= true→ a.no.testBit i= true)
lemma e8R {v: Nat→ Bool} {acc: Scan} {c: Mask}
    (hu: Yq v acc.units) (hf: acc.conflict= false) (hc: Holds v c) :
    Yq v (record acc c).units∧ (record acc c).conflict= false:= by
  have hne: c.empty= false:= by
    cases e: c.empty
    · rfl
    · exact (empty_false e hc).elim
  constructor
  · dsimp [record]
    split
    next h =>
      have hh:= elI h hc
      constructor <;> intro i hi
      · rcases Bool.or_eq_true_iff.mp (by simpa [Mask.merge] using hi :
          acc.units.yes.testBit i || c.yes.testBit i) with h | h
        · exact hu.1 i h
        · exact hh.1 i h
      · rcases Bool.or_eq_true_iff.mp (by simpa [Mask.merge] using hi :
          acc.units.no.testBit i || c.no.testBit i) with h | h
        · exact hu.2 i h
        · exact hh.2 i h
    · exact hu
  · simp [record,hf,hne]
lemma bkN (acc: Scan) (c: Mask) :
    Covers (record acc c).signs c∧ Covers (record acc c).signs acc.signs:= by
  constructor <;> constructor <;> intro i hi <;> simp [record,Mask.merge,hi]
lemma cZw {v: Nat→ Bool} {cs: List Mask} (h: Models v cs) :
    Yq v (scan cs).units∧ (scan cs).conflict= false:= by
  have go (xs: List Mask) (acc: Scan) (hx: Models v xs)
      (hu: Yq v acc.units) (hf: acc.conflict= false) :
      Yq v (xs.foldl record acc).units∧ (xs.foldl record acc).conflict= false:= by
    induction xs generalizing acc with
    | nil=> exact ⟨hu,hf⟩
    | cons c tail ih =>
      have hc:= e8R hu hf (hx c (List.mem_cons_self ..))
      exact ih _ (fun d hd=> hx d (List.mem_cons_of_mem c hd)) hc.1 hc.2
  exact go cs _ h (by simp [Yq]) rfl
lemma ekO {cs: List Mask} {c: Mask} (hc: c ∈ cs): Covers (scan cs).signs c:= by
  have compose {a b c: Mask} (h₁: Covers a b) (h₂: Covers b c): Covers a c :=
    ⟨fun i hi=> h₁.1 i (h₂.1 i hi),fun i hi=> h₁.2 i (h₂.2 i hi)⟩
  have go (xs: List Mask) (acc: Scan) (c: Mask)
      (hc: c ∈ xs∨ Covers acc.signs c): Covers (xs.foldl record acc).signs c:= by
    induction xs generalizing acc with
    | nil=> simpa using hc
    | cons d tail ih =>
      apply ih
      rcases hc with h | h
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inr (bkN acc c).1
        · exact Or.inl ht
      · exact Or.inr (compose (bkN acc d).2 h)
  exact go cs _ c (Or.inl hc)
def axx (v: Nat→ Bool) (a: Mask) (i: Nat): Bool :=
  if a.pure.yes.testBit i then true else if a.pure.no.testBit i then false else v i
lemma ebI (v: Nat→ Bool) (a: Mask): Yq (axx v a) a.pure:= by
  constructor <;> intro i hi
  · simp [axx,hi]
  · have hz: a.pure.yes.testBit i= false:= by
      simp only [Mask.pure,abQ,Bool.and_eq_true] at hi
      have hp: a.yes.testBit i= false:= by
        cases h: a.yes.testBit i
        · rfl
        · simp [h] at hi
      simp [Mask.pure,abQ,hp]
    simp [axx,hz,hi]
lemma ebJ {v: Nat→ Bool} {cs: List Mask} (h: Models v cs) :
    Models (axx v (scan cs).signs) cs:= by
  intro c hc
  obtain ⟨i,hi⟩ := h c hc
  have covers:= ekO hc
  refine ⟨i, ?_⟩
  rcases hi with ⟨hp,hv⟩ | ⟨hn,hv⟩
  · exact Or.inl ⟨hp,by simp [axx,Mask.pure,abQ,covers.1 i hp,hv]⟩
  · exact Or.inr ⟨hn,by simp [axx,Mask.pure,abQ,covers.2 i hn,hv]⟩
lemma aWd {v: Nat→ Bool} {a: Mask} (h: Yq v a) :
    a.yes &&& a.no= 0:= by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
  cases hp: a.yes.testBit i
  · exact Or.inl rfl
  · right
    cases hn: a.no.testBit i
    · rfl
    · have:= (h.1 i hp).symm.trans (h.2 i hn)
      contradiction
lemma b2M (v: Nat→ Bool) (cs: List Mask) (a: Mask)
    (hc: Models v cs) (ha: Yq v a) :
    Models v (if a.empty then cs else Yp a cs):= by
  split
  · exact hc
  · exact cft ha hc
lemma d8m (fuel: Nat) (v: Nat→ Bool) (cs: List Mask) (a: Mask)
    (hc: Models v cs) (ha: Yq v a) :
    ∃ reduced w,propagate cs a fuel= some reduced∧ Models w reduced:= by
  induction fuel generalizing v cs a with
  | zero =>
    let reduced:= if a.empty then cs else Yp a cs
    have hm: Models v reduced:= b2M v cs a hc ha
    refine ⟨reduced,v, ?_,hm⟩
    rw [propagate]
    simp only [aWd ha,bne_self_eq_false,Bool.false_eq_true,ite_false]
    change (if (scan reduced).conflict then none else some reduced)= some reduced
    simp [(cZw hm).2]
  | succ n ih =>
    let reduced:= if a.empty then cs else Yp a cs
    have hm: Models v reduced:= b2M v cs a hc ha
    have hs:= cZw hm
    let next:= if (scan reduced).units.empty then (scan reduced).signs.pure else (scan reduced).units
    have step: propagate cs a (n+ 1) =
        (if next.empty then some reduced else propagate reduced next n):= by
      rw [propagate]
      simp only [aWd ha,bne_self_eq_false,Bool.false_eq_true,ite_false]
      change (if (scan reduced).conflict then none
        else if next.empty then some reduced else propagate reduced next n)= _
      simp [hs.2]
    rw [step]
    by_cases he: next.empty= true
    · rw [ite_eq_left he]
      exact ⟨reduced,v,rfl,hm⟩
    · rw [ite_eq_right he]
      by_cases hu: (scan reduced).units.empty= true
      · have hn: next= (scan reduced).signs.pure:= ite_eq_left hu
        rw [hn]
        exact ih _ reduced _ (ebJ hm) (ebI ..)
      · have hn: next= (scan reduced).units:= ite_eq_right hu
        rw [hn]
        exact ih _ reduced _ hm hs.1
lemma dQY (v: Nat→ Bool) (i: Nat) :
    Yq v (if v i then ⟨1 <<< i,0⟩ else ⟨0,1 <<< i⟩):= by
  have eq (j: Nat): (1 <<< i).testBit j= decide (i= j):= by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
  cases e: v i
  · constructor
    · intro j hj
      change (0: Nat).testBit j= true at hj
      rw [Nat.zero_testBit] at hj
      contradiction
    · intro j hj
      change (1 <<< i).testBit j= true at hj
      rw [eq,decide_eq_true_eq] at hj
      simpa [← hj] using e
  · constructor
    · intro j hj
      change (1 <<< i).testBit j= true at hj
      rw [eq,decide_eq_true_eq] at hj
      simpa [← hj] using e
    · intro j hj
      change (0: Nat).testBit j= true at hj
      rw [Nat.zero_testBit] at hj
      contradiction
lemma esS (fuel width: Nat) (v: Nat→ Bool) (cs: List Mask) (a: Mask)
    (tape: Nat) (hc: Models v cs) (ha: Yq v a) :
    walk width cs a tape fuel= none:= by
  induction fuel generalizing v cs a tape with
  | zero=> rfl
  | succ n ih =>
    obtain ⟨reduced,w,hp,hm⟩ := d8m 1024 v cs a hc ha
    rw [walk,hp]
    change (if (take width tape == 0) then none
      else match walk width reduced ⟨1 <<< (take width tape),0⟩ (tape >>> width) n with
        | none=> none
        | some rest=> walk width reduced ⟨0,1 <<< (take width tape)⟩ rest n)= none
    by_cases hz: (take width tape == 0)= true
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      let i:= take width tape
      have hh:= dQY w i
      cases hv: w i
      · have hneg: Yq w ⟨0,1 <<< i⟩ := by simpa [hv] using hh
        cases eq: walk width reduced ⟨1 <<< i,0⟩ (tape >>> width) n with
        | none=> rfl
        | some rest=> exact ih w reduced _ rest hm hneg
      · have hpos: Yq w ⟨1 <<< i,0⟩ := by simpa [hv] using hh
        rw [ih w reduced _ (tape >>> width) hm hpos]
lemma check_sound {width: Nat} {cs: List Mask} {a: Mask} {tape: Nat}
    (ok: check width cs a tape= true) (v: Nat→ Bool) (hc: Models v cs)
    (ha: Yq v a): False:= by
  unfold check at ok
  rw [esS 1024 width v cs a tape hc ha] at ok
  contradiction
end kP
end
section
namespace tA
open d6 hiding Col
open dD bY eW
open dM.Num (je)
private lemma eG4: data.compat 0= je data.root (0: Fin 15):= by
  change compatibility[0]?.getD 0= je 4060 (0: Fin 15)
  decide +kernel
private lemma eG5: data.compat 1= je data.root (1: Fin 15):= by
  change compatibility[1]?.getD 0= je 4060 (1: Fin 15)
  decide +kernel
private lemma eG6: data.compat 2= je data.root (2: Fin 15):= by
  change compatibility[2]?.getD 0= je 4060 (2: Fin 15)
  decide +kernel
private lemma eG7: data.compat 3= je data.root (3: Fin 15):= by
  change compatibility[3]?.getD 0= je 4060 (3: Fin 15)
  decide +kernel
private lemma eG8: data.compat 4= je data.root (4: Fin 15):= by
  change compatibility[4]?.getD 0= je 4060 (4: Fin 15)
  decide +kernel
private lemma eG9: data.compat 5= je data.root (5: Fin 15):= by
  change compatibility[5]?.getD 0= je 4060 (5: Fin 15)
  decide +kernel
private lemma eGa: data.compat 6= je data.root (6: Fin 15):= by
  change compatibility[6]?.getD 0= je 4060 (6: Fin 15)
  decide +kernel
private lemma eGb: data.compat 7= je data.root (7: Fin 15):= by
  change compatibility[7]?.getD 0= je 4060 (7: Fin 15)
  decide +kernel
private lemma eGc: data.compat 8= je data.root (8: Fin 15):= by
  change compatibility[8]?.getD 0= je 4060 (8: Fin 15)
  decide +kernel
private lemma eGd: data.compat 9= je data.root (9: Fin 15):= by
  change compatibility[9]?.getD 0= je 4060 (9: Fin 15)
  decide +kernel
private lemma eBH: data.compat 10= je data.root (10: Fin 15):= by
  change compatibility[10]?.getD 0= je 4060 (10: Fin 15)
  decide +kernel
private lemma eBI: data.compat 11= je data.root (11: Fin 15):= by
  change compatibility[11]?.getD 0= je 4060 (11: Fin 15)
  decide +kernel
private lemma eBJ: data.compat 12= je data.root (12: Fin 15):= by
  change compatibility[12]?.getD 0= je 4060 (12: Fin 15)
  decide +kernel
private lemma eBK: data.compat 13= je data.root (13: Fin 15):= by
  change compatibility[13]?.getD 0= je 4060 (13: Fin 15)
  decide +kernel
private lemma eBL: data.compat 14= je data.root (14: Fin 15):= by
  change compatibility[14]?.getD 0= je 4060 (14: Fin 15)
  decide +kernel
private lemma e8r (i: Fin 15): data.compat i.val= je data.root i:= by
  fin_cases i
  · exact eG4
  · exact eG5
  · exact eG6
  · exact eG7
  · exact eG8
  · exact eG9
  · exact eGa
  · exact eGb
  · exact eGc
  · exact eGd
  · exact eBH
  · exact eBI
  · exact eBJ
  · exact eBK
  · exact eBL
private lemma esL: cCN data where
  all_states:= fun u hu=> Bool.and_eq_true_iff.mp (List.all_eq_true.mp dHY u hu)
  FU:= rfl
  a5Y:= rfl
  base:= (zL states 32767).mpr dXc
lemma aN8 {S: Finset (Words 3)} (safe: sI S)
    (root: b9 S 0 1= data.root) :
    ∃ r ∈ plans, ∀ q ∈ S,
      permits data.root (q 0).val (q 1).val= true∧ allows r (q 0) (q 1) (q 2):= by
  obtain ⟨u,hkey,hw⟩ := dFp data esL e8r safe root
  change u ∈ plans.map Plan.u at hkey
  obtain ⟨r,hr,hur⟩ := List.mem_map.mp hkey
  refine ⟨r,hr, ?_⟩
  intro q hq
  rw [allows,hur]
  exact hw q hq
end tA
end
section

end
section
def P8.y15 : Nat := 0x971f092f8319e2522b2228d085918880b9db66cf5f136fca780936752009ff85498b00f5e7149510fceb4f5171b66c0c7ff41c4f46b7b600987911a281c0e5f9a39090095629f23080227889538e0ba77ca8216b30353d107f160f8f87ebe8f8058f1265005fb2abc7a011fc716129096ece712f3f01d12bfc588427af29047d516f85a3ef4027f45e8121c964c9a20237684d560b5d74536923545ecdf10401be145f3073e4003fd1ca630fc582d75e01d5c240be8943e2e146f03efb011dc8e1d3039a3b4c009ce800fb5004f9000fb21306c804602c8081c038e4fd7065267e84dc726aa94bf00eaa2c9ce80ff00dbc2ad5466ed5da9006f802bc051f7a00af6c15ed143b60cba96b40b4e60245680bad536cddab02bbb010fb01e3f2b8727c827886160ec7a1180288a39e122f061b96b7ac1934c003ee172a003ed66233c3db348b086bab54db376ac0aeec043ec078fcae1c9f209c39380d19d975837671887603ab4492d95aa85acd8270dc90423b02b3e0004f969690a0d2d304257ceec2251790e8e009f016bdf4697a80e5d8c2d982f528d64e9d3a27ece58fa58be56abd89469d406f0e5c5f090f834dc2680f9df82301fab58a65656800cf01a79046971d8f4e9c2453736aed3a6da62ac2020870a7bc0e46387a20089347281c7db028033e22c0600ad213285fa1b7cc0c080874e2756f78047d30146561229b9b5759ba6da6267d2e02086d945c1f400500dbee9d3a6feba7cdd368cf4b69b491cc6b14209f1f400a350e4febe031792ab6f9b15b0d4017ed166e1c1b774e98099c87f58895db0415e725d05543d0d24b225a42161400fb329178497c00171e044b980f8803ee4100f0c52407cf404f49fb5d2a200b7dbe00cbb6063b923ae400e3963f19e7813bb01338eb07a0e338350d03338c0ff8700373a51827c0e21b70423832dc0ecf0217ea886a1e0047739ce777387bbbba76233a74d2c34044eaa61e783ecad80019ecd3a601f3a742a4eb690040f00a79040380f1c901f3d013d27fc700c7c2f99962da1692b6d8720da4924902738429c26488abc1e252018a3a48b4dc20ba8159c05ee2fb74ad0742684ea04f93f200862940736580460c0032f344e90ec9e2e71c38022745cf87abf14090e0307c56e2a81b79d500033ed220be6658b010bf215e07c9c42ae80fb2875a0f4e8037700e3c0fa022f3f6729a9449376b9113942c071e098f84b493d0a1001e3c2140492d08925197e1887202af0473c44ff80c7e3c000ef00e3c291f0203011bb0203d04807dc0baf38b8080e5a01c72aa00fc2d3f05303ad8200a7ab1aa460c0048f24d4e506d68d0b424d7114e9d32493a23f51df78027faa7e3270b6e0c808f005fb0107f0005a908faeb7cdb66c9254bafd48215daab44a318c02ed7136f9e19e19b677598125f1f970357d1adee05ad537cdbb500b7d00f3d807bf980f1f913e4bdc69f50c89b0e5f94503d3c121685e92109ddf00fb74b95f284e9f2b6003c00aff4837e078e013ddc801f76f8640e49c56b22405ae3a88ba268b1050bc401ed81f1d856bc3e7ec12ac026764238027c031e014f91c06effcabf07c7ab8a66dae822d2011fab45eb5b8e2c512d4500579747b8046efee3b99fcf40d0005859d0942170107cd4023f7b536ff016fcd60061f05aff2d023e015f71814bc8aa6bf2b9f0020f9057409d74e920147aa8b3a067fc127ae46e7231279c987251539c6bf050057809bd2b48011bb693e56d90db624d711c3adf36d9be017b96806dd28ecff05343b536ff10420bd18760e0103ba74c926881f7c04b7b5007fe04b00185e99a3d6d1f9c04ff031dc24927b01d3b677f7425b802fc01fe01dfd1bbc803bf45006bfc13980881a2b2228d08111c8d1035bd0173b31d27e80e6b2705b50817bd89d09014b9670012bb3113b8319e253f35f8696b008fded4dbe011fbd05fbd1dff82d6a3366f8f34ae0601d67575955c3f1f810fe8b53dfd4581c9c076e6da7023b8e8175d8a061dc025787f0b420d3675e29dafe84ebc0e8ec05ce5ad6b480c1c96b5a01f7e6af30193b4e67e9d109f858f87bbe1dcf957c98f580a1ceda1329d41ed0adda7d19a71cc5334036ee4bafeb6e259be84808deb1545041c5187f0c6cfc59d7836b08d3c21c0bd9769e0c0e8903e0e217c518458f87bbdb5dee7cabe4cc7580a1c8fba36abe55b8027771a097ed4e810fa6209fc413f858f01bbc3cfe072701dbc0e7c03412963efc4d211ee021392135a847f9d800cf00b7b0097c2bbe0587e269089e039a0f930e4027fdd0b73cf79e15df0c02742fac050e47dd1b55f2adc013bb8d04bf6a00cf8009f4536c2289758aa2820b7518458f87bbdb5dee3624059c41a802fe994ea0f6856ed3e8cd38e6299a01b7725d7f5b712cdf424046fe1cd0713e01ef8469e10e05ecbb4f581ff1fe8010bf46e0d72ec43b176c01f2af933014bd0e443cb58e022801ff02ed469ec6ab769d334e74eced313ddc7bbb9c8c4369c68d1a70109f956ebcabe4cf89b438de23689b8027771a0adc019f0013edc002fe118790878051c3e26f704a8e0a6871a34e08032f5f5d11a03a3705fb7061bc1a104d64a04942ce20d4017f5caece9583d95856ed3a669ce9d9da627bb8f777391886d38dfc2de0fa0070890a049304adf30ac1c166f4250038f405803078257c448a10f77872533817f80307260549ae099768349e06082579d9d0097a2d500119e1536f80c1c0d1e03df9fe2b805bdf26b0b407078e63a00e9827ea2db70393c13ddb0067c00af804bf40607828b1d5c1f8be8052f20188f4897f1183339e720033f7a013fb403de03d72005dfd4280071e3801b70183e61306976da0bcdea128421013be2b0cdd30103801970a3069d2a0057802beeb2f88c400af803bc86500bfb729d01378566970c01fc0d618c0251fe9ec007aecf005272e93c011381d5e00e5c0b4ee36019781e6f00fc8072b9f03d61ce00bf6cb708e6804ffe2006bfd4204fd6775e0309dc00347652fc1605e8089e7631ccdb36ce6315f403793a00cbf13a382d0143d3a75418c1ee31fcaf50a2500ba9625f3b96013f01a02df9ac2a19f8b6c5b4715aa6e06074a80b3dfce8ccccd558b3baaf175dc49021bb422de1b1f38a44033be2f2c164f284c8bc9ffc78e95070043f4060785433f16d12976b1543bacd6d17d3416844040eeb1392f3fc680b7e6b00303f2a62fe80c0f0a91b804fe022fa8600e2e0a67a3a83b10a69d3fc
end
section
def P8.y16 : Nat := 0x900a7e000fdfc1804be0f821703025f05e5b02f42d0916400bfeb5654810ff040a0ecacee0a9b7cb605a122ca82dc8088c3f0050f0140440230cfe6a97e27aa764de4c18c8db5f9e3a092ff0004afd68032e4e292486d9c9c4856fa3a74e98071c96d3a0a411d9cbb8ee30c3f377a017391b6bf3c50879ee10e8ddb802878120c1d535a27bd1d0eb207f00c80ac11e90d9138a491f9a0ac88db5db1421e7b843a376e00a1e04830754d68b92ed3a7403972037766ebf812f96a7205ea496922c8d71d6af303df04e96c0c1c05af403a7ea2a97069bc06dc06df720143d58104441d4f19b66e9924f495fc8a09c7e594e9d72d054f71d1724601ff01d3e38013fbc9b62b1f338eeddb98a848757000bfb53902f6ed1ae01d646a00afa656d6f6ec3bf84181deb49a02376c0254067e040d606b8ba67aced9165b2ef4359d60ac9bdfe4697a58828d75a6e475205e8143f1c036febcb0800f1e18aa811dfad4ed3d15883fdad84724b4b5916d670802bc027e6b89da656d6f6ec3a92d2d6bacd0077803fdea12e8f30d6810990cbacd64db0d99b003601ebb682b2236d76c50879ee10b7dc188edcc51b91aeb381fc8e090ff2fc850c707ed24740efd0d402fec9bed32a40c2ed66b66807dd956822684b00addb402e71b9b823852024f0b00a3f8409022bba06f90a8a93c13887320c4008de1843bf889c5538df70623b731424183986b459ac501bbc03ffd41c0f00041fd677ff44074e05f7f86a88d80f2012860a5cf01e30ce53cfe087642edd1c817b768d700e1fce8fa69e007467a1ebb120103c07f821a1f1f338eec71008992d32a4086ec8f5a4d011bb6012a033f01affd4a182a3b40c2f12b9ce10e7380457818629ffbe223fe0c0c09890e12085db4a3b8696b92302cfd4a121d5c002fed246ce4ea02cfc103393d0a06b3fb2005ff5ec09d18159abdba0841a0efa04c7014b84d2d07238099cb1699dcf08344c2cf4186f403a7eb395110999d4a0417e200cbfdc2a6dc740bae3f8fb38381f98100077dec09d6579420066f189e8e63a36fa74013fc7b8c7d18b4929c8c4c73f86562d8ac71ba392ed39d80d11484d98a04294871bf5e24bd008dffc021e7301b773fccccb81be0aed0034eb0d6688c40023809c04078946919a508e3b415242114218f10d2cb29cec063a00af817e77c03e7655c69f00ad04cedf08478381e4f31dbca1003378c4f4731d1b7d3a009fe3dc63e8c5a494e462639cc5982d82c003bc4270a5709ec3fd3c4b3a010f66b455cee42a2c8bc004cce73ac35a111a24205feaf4019ed0057b2ddc8bf3fc325709ec3fd3c4b3a00ff261b607946919a50f82c44dc00db50460d3b2af9509b9301abb4208f78427c1beef90848a1cc926fe3de109f014382e3f047e7c4731d1b7d3a009fe2da41151b0083c044f7b027783c236165bd7311c86b7b82c79403ebc20643b2b009acab2a13406c2e072762810ff08972c8bba1d8c16b4db00933110bd4b3b6bf59ab9a081b34a333344bc16226e10f93502e0cfc080084e24d7058bc804078164644d044cc9b0210435d76268413f966aeef041b82d69b60217d882c2668dee0b114843e46933f8084e3bc7680c1c6e90103c3b3e9a52372316694e4929d39198b41018bcf905e8089fe80cde3534bfc721152e5021391db39152381224aa441576b09355041aa202b62dbe7605eab2a74021d0052dd8901c282e1fa8004cf433249782c55959404c2e9016b9a69424017e00cfa694e72314bd24a692bf80067a2be46200e025f6058f0607f206bc05ef77dc47d499227182143dbabb13421a5bc0060e12159d26d9dc25fc3e03e734d284802fc019f4d29ce46297a494dfc950b39f97b749347d240d0e4e2b4808dcd3a27e9a0d12678dac3e812b21feba7cae80ff005ff711f5264899a316c399f036f8073c281a61ecf0517c1e2beb3a2381b1c843117623d8164009ce8327011b804fed80b1e07e19a23f8e41e7b0704707b320702be6a14905c4c09342aec83dedd25472f5ba490cd9c9789001976d86d0848071e8b70da241211267fc7b75a68fa4f134042ec9b8b0011b9344fd2019724cea3d941fbe015f2953360afcc670f4e8047f07a48a00da84000e1764182583ee881d653ad35007fcbdbb8a2d509b11452019724cea3d9401c6f9a00a00c81bcb4d4192a4be412b303c9f84013f9101805bef7f91addf01057e4e9f274d25d3fe658075d936010071c9534be30ee28b54293c494a1ba207594e802be01a803d30d843871c9569d3aa24d3a6a9489275771f4ba1bfc053e1722f030b0c300baa468d155535296289014052ede411c15a8b4f93a6c11fe491401a802fc903aca0469a80390a24d3a6a9698030c01edf15b482a668046ee9fd74cfd74d6fde854fbb092d8c015830802a12c3a001089c0fe40913c2eb203f092a57c54011f88a6a3813f1784495a03a195e7fcdf61be02ebf59da3e09d6545082bfcc300f5f3b8195a4f5b7471ee82e3f3c441e062f4c0c514015ec8a4023730c01edf15b482a7dd41404453b0722b2290087efe068eb59533523600ac1a644d13ca8346999e37caa5a32570301624103f10d85c8033e025cd6c58914e9930037eb4446a809bfa8095da0277eee8fa3e8dc21c1d7f183e0b3d05b8e5f1875161fc848be892f0097aa012fc91f01a9c01b9051146fe5ed30037ef6e9268499a603e76b2a669bfb4155c3a011bd3346330bc812669d1bf862ff25667f29834ad8700d0e528aa668c66c8d122c4a40e6da0b029f8298143f9b655c061fb9003eedf5105dd300cfcabdc92570301624100dfcbdaccacc4f85fc09317a0267a04988084fc44974e9d30a0387eb3c1a457a0fe0027da00df66916da50092b1b468dd4056e0347ea7a142100a10872ba319b66d9ba6c6339cb4ea2fe493ce10e1ebfac050f7827d87a74db30b403a7eab0e7444b8071c037450143da61134019769279c8dce444c18e65d0019e00bfe95545916000e3917a1b168c7d7f3ba3e8fa37087075bec37d4357201af8141d95a7536fa404fc2f00faa9e5c12ae5106e01c700d7cb86001c038edba8073e405401be01ffc60f7a387bdddd0050ff83e01c6901738097c0dfe5a0047c02df1a346814b6015107f08240467656981f9e971f82ea886031fc00c77a37fe09236943b3b2b4ea6d9239f1aa06ff2404efdfc
end
section
def P8.y20 : Nat := 0x19f80017e1c0052eb3c53a010bd46ab056c14e3f701ddc046f8a02e7177b8fa5c81e1c09ce858f28079d80fbf8029ff520bf5b015bb04b3b6c8898037e5fb4038e6ac8352740bdba69a24ba251d9da001de961c12a0103b7aa76d79f44a3e8d4fba36d8723a6905aa7f35e16d48202d786289211201c7e98efa9521dc05bf0be3e0c000ff875015bb7e8301facf6be0657c096f69fcf80047e012fd0181f025bda7f3e0011f804be1407f87a784c7e0155c0d4e4058f1a700d5c9828b803fe8c02e7818bc80c1c938a4c1bbed08e7c23de03af384bc07b7e044b97e47841688767fa016bc03dfc062700fffc7f2d2de9fdfb742b78c0ade9fdfb742ce4b4025764d251a738d3b80fee2a97384bc01f720567e00481a9cbf23c2bd007fd138014bc3ab788051397e47c3ac24ff6b7a03772035f817407f81f9837ead0173c655f81f6bddcc79950077da8050eb2e01d1d9d006fb6b7af54aab3d526cf9608ee032bf515539058381d9df91e414007ff6b7a0377c404c227dee02f3f54fe382fdc038f8a0427c5283afbd2027fb296c028780e7f1c5807dbe38b020b8e203c7e019bc7dc03c7016b92714bf6bfac902ff8345c695f752f00a5c078e7bc08977e7780a1e8dad1a35bd57ed518656a00bf6e4f975014bd629567aa54cd167f300e3c45c9e3eb4268071eb14e9c69cc07efc3b43070a01df92715ac8808fc049e78036fc40403c77e9fab0a228908068e0827938068ee4e622164f0a4fc0393bf87eb6f4ec03d6801c7896b0003bddd800f9dd629d38d38072e925228202638939da06d7018bb011b816df882020bbf3bd5a30003fe8d370d4d7bbb9f4ec01d6cdfc044a1bb80b7e9780b0e0237e82bfc085b5208195f03006fb037ba5017bb680672e0e5780784359a74f88807bc043f4cd3249745b324b4d3a74e808af8e21093f503a39c02edc060e0347549abe200f4757907608600b7eaa767401df8a24844807ddbf4b521ff1541da2fee2d008ddb45d2e47c2ed0df20ec105ea26596c0143a58141440d8fc006df8e25240a8f00be7844fe0239d89f5017d4301dbbe87b1afa0071da03077e6785c012f20e00087809bc037e00df9d006fbc534b33a69480b5d2b124925fe031e2e9f072b8c09da1be00bf0157c0e1f42e970933bf3bed7bb98f3005be0657c0c01bec044ecc090e9405eed028b8c09c1cae3027686f802fc055f2036f0167f0ccc41bec044ecc090e09b718138395c604ed0df005f80aaa887e472c387f761cfec52d49b002cbc3ab466aa02278c55082c62a81c9fa837dd1dae0e77834b5ad55b54b484870f0103c8e807dc0d4e7a4a343c05cf032be060fe110cbe019bc831fc28de01bf0187b4b0d0940bcfc470101c046e0687eb3ba70107cb5a00bfbdaba03b7fad761d69d3a74cd00f1feb379fd66cdd3602bb92f949740da700bf851bc037e030f6dd3f49039bfcd78081ecd80efc046ed6bc80ceed26e850eb45dfc70257f47d79fae25cae80e1f05ea5bb0ea4925a040704c3f506fb870de808cfbf39d8b0036e037f006fe0bdfe1788a0bda18149e82c4070296dc11ae5b403bbbb812ce4c1039e02e7cbb18163cd6b0003fc05ce0307e98efa6905ec5020fdae0bda18149f8b0d8131d744ec4864f3d0103c281e039f56d7fca0d18000a56ab00180c1c044fc033701abe0056ea6779dc0887eb0014b80dde9003e00af600af0103c083e978f80dfdb12d80f5da251a3466da318c05b70333cfe047e11c32dd9400ef020f9a9025f91f02168b40bd70068e406bf02e80c1dad3b13ba10c564d35f4e71a770ca1ce12f007dc8159f801206a7260172039f037785f79b8a5278b717875a12143f97f817d0673d8ca7018d20b2c7a19a018fbb00066ed1369d86fa3a38a38c564d35f4ee69dc03f701abb159b80f9c05ce0447681a9c9dfe11df022b901db90213dd1d3c5bf42c500684967c3a824b9e251073e244e7031b82a1c2685001838ad7c017ee258700a5c74f16e29ec644689c7440173c407fa4d8ca1039ddad24224b4b40aa784b7fa00125e80019f1a34680de72d00fe51108718ac9a6be9dcd3b807ee035762b34e9460aa580013e0207b40bd7002be016fa18029e16ec080085dc8369d866801df0d99102015f0127b004be3562ec08758369caba74714eb0c052ec9a6b4ee69dd0016b842d1701f380b9c088ed03538ac5e0096709b8a2f17712c38052e3a01b70143c3dbf9fe609676bf9f00cbe31c007782abc0f0e4815dd9447c003ebe73710174ed654b3c1654b59567881655a33c359b131d16328575c06ee0bbf2c9a88ff90d02f5c1fc205d39080fd019bf816809dcd5d65cd5e6cf6eabce736039b3d690990a8dcf734b7921ff068cb403ebe1e8201d80eddaca96983595654b4b2ac556247b265053fe408afd714296e1b87029b806dc050f0044f18099e20ffcf4040f6b7ad409ee45aa4581c9e99021bc6690b7bcbbbf1c0197821be049690213920587174b90183b7f1842005a7eaa1570443f7711d189eeeeee467380c3f7605e8063d9007dd8013f8001ded20213d2b4019774c060e0227e98a02d38b45c0d8e050703538b0dc0a2ff8fc12fae9a083f08ad4736039b011b9a70a028955c116fdc4735bdddcd4697c656901a1a804342f3ff7e0006f8081ed68e00c5eb0d8078edead6b90925d1c62f27471001f3b00dbf52f2bb250493b1350ceeb5587721181addba99a7cabe00db9ba5a40bee4844906d39f63d836fe5a0407c5a0668cabf14e3a4844906d393fdd928321da10a02e6c03ef0e6c073602372132081786dfc81d9e80f5a31a240113c687b0038e8017e0057e04a00ef85df48402bf0077a5dff90a00dbc039f80835c000ef60777640aae3397ba97b958805cfc08977e7780a1e8f5d8e105910add450077a5dcf9403efd2e93d1b325bbeb3cabe00db9685e205fc
end
section
def P8.y28 : Nat := 0x22d17017380f9c174e6dc7ead27ab26a1a3c019e009f851ba043fe807977004ef40337e00cbce7ec38027e8c113b082e94805ee02ed5629564078e7bc450169c5a2e055767a044701ab8105ce00ed27ab26a1a3ed70009f851bb0072e01cf6a35c000ef6900bdc05daac5d640a4fc0687fcbb07024b825dc60aec1cae304707238c0dc1c6f220f7c017e00af0103da0d2686552a1956894655ba94197ca2146ec20015f03a8073d8013eb20814bda00c435d27660df76180bb072b8c09e0391c606e0e379107be00bf0157c0caf8001dec044ecc090e094902c886f088fb51f405d48068e026774c068fce1008f8057c974019727eb81405aec076ee75bec58db007782dbce2920307268d7f032b2008e43702cb81ebe855e30af076a2bffa24c805decd100c42524d621c8ba3413f4a01b7806bc090e0737e8c809dfbbba3ee013bf747ddca88df605dbf71005f806ffb8f7715c65055ace8037db5d3a2f949ea01c79802de06c61f90c81fcffff1a61c804ffba026fe2c0409face97d8ac9a5201afa9de4dacd17c442f56d334c934c9ac003ff0722e8d01fc82771782f624c8068edb90007de884d292a5a16a512a6d86dce77d92129629933daeaaa77602a38081f9c10c5e00af818bc3a0247d337d8b23488b7b2016bc091f4cdf62b9240377b02139fc5d0b6fe1d4c0b4c092d4a256d86dce71a92174c2d00e9faabfdc040fce0862f0057c0c5d462305ec0147a1689dbb572181580047e012fd12305ec0147a168a30474b8f9dda1bedc5a58c0b1eea770300778185dbca905ec5c17a0627c000ffa7f3e0011f804bf43e62015bce6604d64087724224cf23f82f624c8070f8001ff4fe7fe041017c1811f4142cf9ab60bda181f9c71aee1e9edc5c7001de0aaf01e3d36c068e4815dd945be8087ff403fb812de867c9b02aacc032e59b198066023701e3af63c038f197ecd00207c6fae25020fc6240abf18089e4e01abc01db90b5784fbda06d7ba02978160089da02c76b40d4efcef62c6059f20c000ef6026763e4763e77686fb71718fe348480e1da06a727cf851fc166e06276680f0f912029766ce01ebb4d629c28098fd4544ec0f0e37d71157851fc2c2e12053d50173e3111804bc8006fe4cee0bda1dd2484480b5db0080ed2d3018c38121e00b9dfc7b0133b01cf802fc73eececee98df6e2e5d8e0043c080e69501a7ba601c724060e4116ee99017bb274f8713d9ffec5658c446d65204a028f2009fc17b43ba490fe08080be27c000ef60267604571cfbb3b3ba637db8bbb1a60e30219c552e4160e07677e4790003fef403bf8e047fe912f0067966029b64017f006fbc0161da573b9a73bb034da4f9174e731f2b901e3bff3c82e8083f76303f9de71c55b001a380ddfa85a8e0099c901839207a7ea2a37384bc04d70173f0225cbf23e0595a05eb841a00403eeca42ad80f1403077f7942f35a05ef11a6aadabfcba6948101c924924b2ea0011bb680bdd8ae5c82c1c0ecefc8f209dc5be252a5201df66b3a00df6d74e8be527a8071e99a64924d17f4bfae9d3a7404c79e3fe2ffe79000f7dad705e8033e0300cbf54a6803ef0b1254fba8fa2fc288709dbb121ebc040f8c0c4f818037d8099d8f91d9d9dd31bedc5c7006ee024f359d6c078a6957f12d8073d807fda2b2738d19d45653ae8e33376a024f248720081df0151c04ef8e2c230bc22be032705cb91c022708f554a8eb1a1ec00e39fe3cf4040f08cf807bf8a3e014f259168d64d0273940e78081f008cfc80da720019fa564b207b005cf107be0207c0a57b60443f7711c491c4700fdcb26809dc98212bedf5c00878073d9fc08f41b87595e7198066164f08cfc3da008060e029d04e8050ee80955adaa4b5c6916d56b8c05af1d01402b802fdb194b04030f00bfba842903c3a28067cc0032f158dc8dc8d856e8399fd7d285a32840fe003176048f0067fd74028e028011fc031f044e7c2808a7ebd4b3c40b79aacf1ff008a11e9a097e08a7ebd4d63ab2acf001c76c67cac4fcf0f686840487750f480a1d80e9db0103b8d555b666b6df2c563723723615bbb7799fd1e0250b4653a8be2aaed0203a2745d43f68b02e7808be0141e739ce730163f33fafb5acb403ebc2032b8071c076ed654b52a1acab2b02cd2c50f83594a66ede01eb8e938293241a0efe1c5fa94836dcbcce04e700e3b789b14b38209d80f9c036fc044771ab4056dbe59436d9eb6813f4a24011f0077c451f0041e89c7eba03cde5bd595654038ed22bff2b02d4b38209d8165f8074e938d5a02b6df2ca1b6c75b6813f4a2402078199feb023fd33bd8ae86d1996000e5d8073d900e78065dfd95437d1c55ba7ca0e1caf941f48ed62e7b5acbf698b93b00017e020f6b6017fa64033fd76b99c2aa9f47199be72258324b4e4c2be4af900b5feb740227568230a7dc0d8e0ba71a538071dbc4d8fe67cac046e03c7128bb022dd2f3477808af8a0277212053da9465239c7001de041f0097816be8a724280c0143b4294064af752f72b100b9f8112e107fa0469e01ff1f81d5c8199c9644b593409ce501df1a0207f25e6e39399002abd9c7210a19c744e8053e86852800f1c5d2e4060ec40ba72101fa021ff40d87ae2a067800e3b63f8217c7c18001ff0ea02b76832dfacf6bfc0627c000ffa7f3e0011f804bf1c05f3c7311c036bc712adf0295ed8110fc97892388e01fb964d013b909078e00ef851fc
end
section
def P8.y39 : Nat := 0x5ec92424dc2cbc270ea7091c3c64501ae76129fc38f10c7de0e74b382119e152e2e5ceeeac1ea887681e9c415c15cf05051e94c918314b3b30af44385b160458e317e7a92560cf1027d0ea2c8c18a5c56c96485e8870a524185e68c08c1c2210ac307949c3a0341815230753c1173b075321da1d6bc1411bc2049e0c9197afac3060a12b0a89f33e31452c90bd100846c3431510856183cb47ac89589e97ebd51d1bebe2616171211a20997dda3d2222560c3ed18aa720a20fe3c987113343ca44310783c9608d11e0f5440fa80c071cf047a2c81f43c1414b8206760c3ed18be2ba829e08c3b2914e4d944c150fc9f40f09386028a121c187da3154e414f0461d948812ae0a9d0569d8249d04fe2da166a96b9f604e185477b068b849615d69a92d1c15a6d241ed7d058f1c44482f2015e0a54576b65660a99e7fc634346680e000b4e1d9a0a785b81a578b8bd409660a951c1420646470532d13621a711b003d5053dac13261883fcb2cae5dcc212302c282e130b521c9a739136a1fc69283990e8e1831b7f4f090a1082c2a104020ee10438c00847443523e3860f8a8b8f34c2f7bc9aa8a432f13bf6745d456b27219112474e0c2c2c23c9b830a130a0454a04304bacb2e8e35b4882d810c0e3860c02e38c761e52c0310e930b65c130e0b09319b2b88491e810f608c78301bbcb8f1090773461081323f20bddec0f2e35b32b0a8085ec3015197c2db8a083e34bd3009c30a91ac382c347f0cd83b04017552166861022889995cbb9841126180984f46e8a1c5bdee60c0074500269e1861848386270e1f2c305273c1043bc80c503e5063e07971b2c20e325614c21f1a0b83511332b977308224c301309e51bcd8bb4828435f685e5125c12a8ba591919978952b4b06e6464644cd8da45f67a903730f3b232289489113420d548aa51148c89ce1b1d3bcf4d80f8f024beb1678a1d03f163060192e1a205f2e05b2de88408417b55d59df8f0414714382490d40d183c91f8023d7bb16507f588801bec82085f9f4c906822822889a04f13e9a408630618a9f82469f5e16692380301e0c383830e0c32382ff6006e839a22770a0c38b48e1848c8a4582823d2ac140840840a1020c3860a2a415258442041ff7ae5004eb490021810bd8602a32fddf21624151f1f160b06688408427024166820851208a2820816e3e3c26c90dddc2c69854042f6180a8cbe7e9d6153f1ba52d21823959aaacb808e5668851aa7384640844801a6ec34a5f8d3242d0c420a0410830c2041035b6d921bdf2e844ee1187261c20410cb0065371808f98089980862a0217281a50bd438b417bcd47069d582100643718122a1811251c2062ab8d49456212827c70f1bd11e418ed468cbe2ce806bb4112208b1208448822048212aa1c792608fcf30cc38383237c483ce8f708214c31afe841e1e1c18261bdc5c112503810ecec3dae046ae0a8b2c14824cb2c8702980d300ea961e1a08a08808e28e48822af05803e160c10e089dc151658290554a88a0861078787060985458438610fc912471010c24504504404214984dc9c144479b1080e8f440677ad82451c430fca940c5565bd658d5d6111e6c5635952c4d2e8a0f29b29c1ea3521849c867d1b134b883df2600914c82083461ec1e86e59858522c191bd3051938c19918a1c9e47a661014a0e3118187429b5420cd904255011c106676d5af0aa28714b3630e0c20d87830b0f8e0c33e4f01743424b2deb2c6aea08208895112524523c147e0b62686f73b24176d8438610a9612b2f0a47073bccb0c18585804f848c089da97e101686908000ca68b951aa6297aa2c2430810b3010e524583f322c3854d13301902501e849f1c1e5e5758440643a2b399a5901f7e104103c04704199db56bc2a8a1c52c030570a0b99a580ba1a12596f7c5750410444a889292291e0a470228216747870420a1bd8db0f1c1c309f13228d20228e849f1c1e5e6f44e9a8fcf0ad2c160859afc2b49095f948d04e30d245842670c1c6c69755668c08a30c18fc803a18084951c1c7051a3548114456ea021cae1c108285468e28aaa0212a35fbfc
end
end
end

end
section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section

end
section

end
section
namespace nD
open gX.lO
open dD gX.Cover
def Cz: List Nat:= [662,684,920,1880]
def NV: Nat:= P8Digits.n11
def kN: Nat:= 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000005000000000000000500010111000101170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f000000330000007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f0000000000000000000003030000070f00000000000000000000000000000005000000000000000500000000000000050000000000000005000000550000007f000005050000070f011117770111177f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f000000330000007f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000010000000f000000000000000000000000000000000000000000000000000300030007000f000000000000000000000000000000050000000000000005000000550000007f00000000000000050000000000000005000500050007000f011711770117117f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000011000000000001010500000011000101170000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000330000000000000303000000000000133300000000000000000000000000000011000000000000000000000011000000110000000000000055000000110000007f000011110105175f000013330105177f00000000000000000000000000000000000000000000000100000000000000330000000000000000000000000000000000000000000300030000000000130033000000000000000000000000000000110000000000000055000000110000007f00000000000000000000001100000011001100110117055f001300330117057f000000000000000000000000000101030000000000000505000011110103173f0000000000050005001100110117033f000000170007077f0013137f031717ff000000000000000500000011000101170000000000001555000015550103177f0000000000150055001500550117037f0015157f051717ff111717ff171717ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f0000000000000000000003030000070f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000010000000f000000000000000000000000000000000000000000000000000300030007000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000050000000000000005000005050000070f0000000000000005000500050007000f0000000000000005011717170117171f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000033000000000000030300000000000013330000000000000000000000000000000000000000000000000000000000000101000000000000000000000000000100150000000000000101000001010001011700000000000000000000000000000000000000000000010100000101000001010000000000000505000011110015157f000001010000070f000013330015177f00000000000000000000000000000001000000000000000000000000000003030000000000000000000000000003000300000000000000000000000001030303000000000000000000000000000000550000000000010013000011110013137f0000000000050005000001070007077f010101010117033f0103173f01371f7f000000000000000000000000000005050000000000000101000001010000070f0000000000000000010101010117055f0000010100000101010303030117075f000000000000000500000000000015550000010100010117000015550013177f00000000010505050105175f01571f7f010505050117073f11171f7f11771f7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000033000000000000000000000000000000000000000000030003000000000013003300000000000000000000000000000001000000000000000000000000000003030000000000000000000000000003000300000000000000000000000001030303000000000000000000000000000000550000000000000505000100070007077f0000000000000113001100110013137f010101010103173f0117033f011f377f00000000000000000000000000000000000000000000000000000000000001150000000000000000000000000001000100000000000100010001000100010117000000000000000000000000000000000000000000050005001100110015157f00000000000100010001000100010001000100010007000f001300330017157f000000000000000000000000000500050000000000000000010101010105175f0000000000010001000100010007000f0001000100010001010303030107175f0000000000000005000000000015005500000000010505050117055f011f577f0001000100010117001500550017137f010505050107173f111f177f111f777f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000001100000000000011110000001100001333000000000011001100000011001300330000000001171717000000110117173700000000000000000000000000001111000000000000010100000101000013330000000001010101000000000117117700000101010303030000010101171377000000000000000000000011000015550000010100001555000101170007177f0000000001111777011111110157377f011111110517377f0117133f055f377f00000000000000000000000000110011000000000101010100000000011117770000000000010001000100010013003300010001010303030001000101131777000000000000000000000011001500550000000001171177011111110137577f0001000100150055000101170017077f011111110537177f0113173f05375f7f000000000000000000000000011717170000010101050505011111110317577f0001000101050505011111110357177f000101170107077f0113137f035757ff0000000000000005000000110117175700000101011715770117155f033f577f00010001011517770115175f03573f7f0115157f053737ff111f1fff177f7fff
def aAh: List Nat:= aV.unpack 11 22 0x2a2d38a2b43a784c68d916a2ab98722e25b4352668c65872f0594ab14ca96
lemma b9c: aAh.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAi: List Nat:= aV.unpack 12 22 0x8c98c58b889688d87485a84d79475870c70a7066d06b06856706495a4592554551
lemma b9d: aAi.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAj: List Nat:= aV.unpack 12 22 0xd09cd4ca4c91c58c52c4ab8cb48b28b05ad8a94a92a86a68a519a498a9689468cc
lemma b9e: aAj.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAk: List Nat:= aV.unpack 13 22 0x260d2d09584a0e4e12298e146522b1132898c48e22710e878429a0d503c819b611a98d24
lemma b9f: aAk.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAl: List Nat:= aV.unpack 13 22 0x302780db845c12e05690b2858c2aa5534a86542aa0d4d0a5851c28874259c94ce261930a
lemma b9g: aAl.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAm: List Nat:= aV.unpack 13 22 0x330d94ac98648b243912c88e40f1918c4c60e2d3119889c42e1e3099849c22e0cb063823
lemma b9h: aAm.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAn: List Nat:= aV.unpack 14 22 0x870a18c85a212683620aa82a60a3825a08b81ca03c80ade017501d057145c146e01b096a45a18
lemma b9i: aAn.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAo: List Nat:= aV.unpack 14 22 0x922a489920e4789152451911642a90a6423905640b8e2a3488ca23038ae22948a4a28689a2231
lemma b9j: aAo.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAp: List Nat:= aV.unpack 14 22 0xa252892a21a868a10e8259e027099a46618961a550951254194b25149446505934a4a8928a4a1
lemma b9k: aAp.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def aAq: List Nat:= aV.unpack 14 22 0xc4270c2c2cb091c0e3034c0b2e01b302c85b126c0cac22a90aa12a82a922a28a522928a32a8ac
lemma b9l: aAq.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awl: List Nat:= aV.unpack 15 22 0x2059406680cb018e02d40478079009de00ba017140e20dc14b80a6c02d481a81b4316824c6098a1312a
lemma aUo: awl.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awm: List Nat:= aV.unpack 15 22 0x2184c2d285690a62148c28984c9098a130c246848b090e113422584470866103c1c28349053209540d4
lemma aUp: awm.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awn: List Nat:= aV.unpack 15 22 0x2414c7408e0b194630a45848a8d1492281c4a488e91162229444a88630e421c4438186950cb218c4311
lemma aUq: awn.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awo: List Nat:= aV.unpack 15 22 0x281a502c9c0334126424c509891310a6124ac0950b292650649849249231a452488390d92162429484a
lemma aUr: awo.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awp: List Nat:= aV.unpack 15 22 0x301c6034c0597006d00d860b0876096c035601a6414c0e918d212a305450a8935105a18541ca828d038
lemma aUs: awp.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awq: List Nat:= aV.unpack 15 22 0x38217030e051c093600ea01cc039183221e425c80d8a83141e229c415860b0a160c2c14d82170356049
lemma aUt: awq.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def awr: List Nat:= [28802,28930,29185,29697,30721]
lemma aUu: awr.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by decide +kernel
def a8U: List Nat:= aAh ++ aAi ++ aAj ++ aAk ++ aAl ++ aAm ++ aAn ++ aAo ++ aAp ++ aAq ++ awl ++ awm ++ awn ++ awo ++ awp ++ awq ++ awr
lemma b89: aCm a8U= NV:= by decide +kernel
lemma cOm: a8U.all (fun g=> (jO 15 g).all (fun v=> kN.testBit v))= true:= by
  simp only [a8U,List.all_append,b9c,b9d,b9e,b9f,b9g,b9h,b9i,b9j,b9k,b9l,aUo,aUp,aUq,aUr,aUs,aUt,aUu,Bool.and_self]
lemma cDc: (choices 6).all (fun xs=> NV.testBit (pull 662 (F5 xs)))= true:= by decide +kernel
lemma cDd: (choices 6).all (fun xs=> NV.testBit (pull 684 (F5 xs)))= true:= by decide +kernel
lemma cDe: (choices 6).all (fun xs=> NV.testBit (pull 920 (F5 xs)))= true:= by decide +kernel
lemma cj5: (choices 6).all (fun xs=> NV.testBit (pull 1880 (F5 xs)))= true:= by decide +kernel
lemma bx7: (choices 6).all (fun xs =>
    Cz.all (fun n=> NV.testBit (pull n (F5 xs))))= true:= by
  apply List.all_eq_true.mpr
  intro xs hx
  apply List.all_eq_true.mpr
  intro n hn
  simp only [Cz,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp cDc xs hx
  · exact List.all_eq_true.mp cDd xs hx
  · exact List.all_eq_true.mp cDe xs hx
  · exact List.all_eq_true.mp cj5 xs hx
private lemma ab5 (ns: List Nat) (z i: Nat) :
    (ns.foldl (fun w n=> w ||| (1 <<< n)) z).testBit i= true↔ z.testBit i= true∨ i ∈ ns:= by
  induction ns generalizing z with
  | nil=> simp
  | cons n ns ih =>
    change (ns.foldl _ (z ||| 1 <<< n)).testBit i= true↔ _
    rw [ih]
    simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      List.mem_cons,or_assoc,eq_comm (a:=n) (b:=i)]
lemma b9b {n: Nat} (hn: n ∈ Cz) {f: Col→ Col} (fi: Inj f) :
    pull n f ∈ a8U:= by
  have ok:= List.all_eq_true.mp (List.all_eq_true.mp bx7 _ (a8I fi)) n hn
  have se: F5 (colors.map f)= f:= funext (K6 f)
  rw [se, ← b89] at ok
  exact ((ab5 _ _ _).mp ok).resolve_left (by simp)
private lemma QX {n: Nat} {f: Col→ Col} {p: Col × Col}
    (hmem: p ∈ sides) (ha: adjacent n (f p.1) (f p.2)= true) :
    (pull n f).testBit (jB p.1 p.2)= true:= by
  let e:= jB p.1 p.2
  let step:= fun (z: Nat) (t: Col × Col)=> if adjacent n (f t.1) (f t.2)
    then z ||| (1 <<< jB t.1 t.2) else z
  have go (ts: List (Col × Col)) (z: Nat) :
      (z.testBit e= true∨ p ∈ ts)→ (ts.foldl step z).testBit e= true:= by
    induction ts generalizing z with
    | nil=> simp
    | cons t ts ih =>
      intro hz
      apply ih
      rcases hz with h | h
      · apply Or.inl
        simp only [step]
        split <;> simp [h]
      · rcases List.mem_cons.mp h with rfl | h
        · apply Or.inl
          simp [step,ha,e,Nat.one_shiftLeft]
        · exact Or.inr h
  exact go sides 0 (Or.inr hmem)
private lemma ayI (e: Fin 15) : ∃ p ∈ sides,p.1 ≠ p.2∧ jB p.1 p.2= e.val :=
  (by decide : ∀ x: Fin 15, ∃ p ∈ sides,p.1 ≠ p.2∧ jB p.1 p.2= x.val) e
lemma Cu {m n: Nat} {g: Fin 32768} {f: Col→ Col}
    (sub: m &&& g.val= m) (hn: n ∈ Cz) (hr: Renames g.val n f) :
    kN.testBit m= true:= by
  obtain ⟨inj,_,ren⟩ := hr
  have hm: m< 32768:= by
    have h: m &&& g.val≤ g.val:= Nat.and_le_right
    rw [sub] at h
    omega
  apply List.all_eq_true.mp (List.all_eq_true.mp cOm _ (b9b hn inj)) m
  apply Bz _ _ _ hm
  intro e he bm
  have bg: g.val.testBit e= true:= by
    have same:= congrArg (fun y: Nat=> y.testBit e) sub
    simpa [bm] using same
  obtain ⟨p,hp,ne,eq⟩ := ayI ⟨e,he⟩
  have adj: adjacent g.val p.1 p.2= true:= by simp [adjacent,ne,eq,bg]
  have here:= QX hp ((ren p.1 p.2).symm.trans adj)
  simpa [eq] using here
def eAg (m: Nat): Prop :=
  ∃ g: Fin 32768,m &&& g.val= m ∧ ∃ n ∈ Cz,
    ∃ f: Col→ Col,Renames g.val n f
lemma cCr {m: Nat} (h: eAg m): kN.testBit m= true:= by
  obtain ⟨g,hg,n,hn,f,hf⟩ := h
  exact Cu hg hn hf
end nD
end
section
section
open dM dM.Num

end
section

end
section

end
section

end
end
section
namespace tA
open Finset Filter MeasureTheory bY eD dD eW k3
open d6 hiding Col
private noncomputable def cost (q: Words 3): ℝ:= val data (q 0).val (q 1).val (q 2).val
private lemma Yl (q: Words 2) :
    projected cost q= ((Ga data (q 0).val (q 1).val: Int): ℝ) / 6:= by
  have keys: List.ofFn (fun c: Col=> c.val)= List.range 6:= by decide
  unfold projected Ga
  rw [← keys,List.map_ofFn,List.sum_ofFn,Int.cast_sum]
  congr 1
private lemma cQp {r: Plan}
    (h: ((List.range 18).map (getInt data r.potential)).sum≤ 0) :
    (∑ a: Fin 3, ∑ i: Col,QO r a i)≤ 0:= by
  let e: (Fin 3 × Col) ≃ Fin 18:= (finProdFinEquiv: (Fin 3 × Fin 6) ≃ Fin (3*6))
  have code : ∀ a: Fin 3 × Col,(e a).val= 6* a.1.val+ a.2.val:= by decide
  have sum_eq: (∑ a: Fin 3, ∑ i: Col,QO r a i) =
      ∑ j: Fin 18,getInt data r.potential j.val:= by
    calc
      _ = ∑ p: Fin 3 × Col,QO r p.1 p.2 :=
        (Fintype.sum_prod_type (fun p: Fin 3 × Col=> QO r p.1 p.2)).symm
      _ = ∑ p: Fin 3 × Col,getInt data r.potential (e p).val:= by
        simp only [QO,code]
      _= _:= e.sum_comp (fun j=> getInt data r.potential j.val)
  rw [sum_eq, ← List.sum_ofFn]
  have keys: List.ofFn (fun j: Fin 18=> j.val)= List.range 18:= by decide
  rw [← keys,List.map_ofFn] at h
  exact h
private lemma aTU (z: Profile 3)
    (uniform : ∀ a i,mass z (fun q=> decide (q a= i))= 1/6)
    (safe: sI (support z)) (root: b9 (support z) 0 1= 4060) :
    score cost z≤ 0:= by
  obtain ⟨r,hr,hallows⟩ := aN8 safe root
  have verified:= List.all_eq_true.mp ciV r hr
  simp only [c4D,Bool.and_eq_true,decide_eq_true_eq] at verified
  let g: Fin 3→ Col→ ℝ:= fun a i=> QO r a i
  have hb: (∑ a: Fin 3, ∑ i: Col,g a i)≤ 0:= by
    simp only [g, ← Int.cast_sum]
    exact_mod_cast cQp verified.1.1
  have hs:= Ec cost z uniform g (by
    intro q hq
    obtain ⟨hbase,hlinks⟩ := hallows q hq
    have h:= verified.1.2 (q 0) (q 1) (q 2) hbase hlinks
    simp only [cost,g,Fin.sum_univ_three, ← Int.cast_add]
    exact_mod_cast h)
  exact hs.trans (div_nonpos_of_nonpos_of_nonneg hb (by norm_num))
private lemma bvv (z: Profile 3) :
    b9 (support (project 2 z)) 0 1= b9 (support z) 0 1:= by
  have ext: iW (support z) (support (project 2 z)):= r9 z
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp only [gP,lJ ext]
private lemma b86 {ε: ℝ} {μ: d5.Dist}
    (laws: Laws ε μ) (p: Profile 2) (root: e4 p= 4060)
    (live: c7 μ 2 {y | support y= support p} ≠ 0) :
    ∀ q ∈ support p,q 0 ≠ q 1:= by
  intro q hq heq
  apply live
  apply aoX laws (support p) cost
  · intro w _
    rw [Yl]
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (aC1 (w 0) (w 1)).1
  · refine ⟨q,hq, ?_⟩
    rw [Yl]
    apply div_pos _ (by norm_num)
    exact_mod_cast (aC1 (q 0) (q 1)).2 heq
  · filter_upwards [laws.uniform 3,laws.triangle] with z hu ht hs
    apply aTU z hu (tq ht)
    rw [← bvv,hs,gC]
    exact root
private def Ml: Finset Col:= {0,1,2}
private lemma ekS: nW 4060 Ml false:= by decide +kernel
private lemma esJ : ∀ a b: Col,
    adjacent 4060 a b = !(decide (a ∈ Ml) == decide (b ∈ Ml)):= by decide +kernel
private lemma dMC : ∀ a b c: Col,
    jW Ml 0 1 (![a,b,c]: Words 3)= false →
    jW Ml 0 2 (![a,b,c]: Words 3)= true→ adjacent 4060 b c= true:= by
  decide +kernel
private lemma dJH : ∀ a c: Col,
    jW Ml 0 2 (![a,0,c]: Words 3)= false→ adjacent 4060 a c= true:= by
  decide +kernel
private lemma cjq {u: Nat} {a b: Col} (h: adjacent 4060 a b= true)
    (allowed: permits u a.val b.val= true): u &&& 4060 ≠ 0:= by
  simp only [adjacent,Bool.and_eq_true,bne_iff_ne] at h
  have ne: a.val ≠ b.val:= fun he=> h.1 (Fin.ext he)
  change (a.val == b.val || u.testBit (jB a b))= true at allowed
  have hb: u.testBit (jB a b)= true:= by simpa [ne] using allowed
  intro e
  have bits:= congrArg (fun n: Nat=> n.testBit (jB a b)) e
  have falseBit: (0: Nat).testBit (jB a b)= false:= Nat.zero_testBit _
  rw [Nat.testBit_and,hb,h.2,falseBit] at bits
  exact Bool.noConfusion bits
private lemma eAj (q: Words 3): (![q 0,q 1,q 2]: Words 3)= q:= by
  funext i
  fin_cases i <;> rfl
private lemma eol {ν: Measure (Profile 3)} {S: Finset (Words 2)}
    {z: Profile 3} (entry: gT ν S Ml false z)
    {r: Plan} (allowed : ∀ q ∈ support z,allows r (q 0) (q 1) (q 2)) :
    aGE r:= by
  obtain ⟨q,hq,hdis⟩ := entry.disagree
  obtain ⟨w,hw,hag⟩ := entry.agree
  have hcross:= (entry.grid w hw).2
  have first: adjacent 4060 (q 0) (q 2)= true :=
    dJH _ _ hdis
  have other: adjacent 4060 (w 1) (w 2)= true:= by
    rw [← eAj w] at hcross hag
    exact dMC _ _ _ hcross hag
  exact ⟨cjq first (allowed q hq).1,cjq other (allowed w hw).2⟩
private lemma bEd {p: Profile 2} {z: Profile 3}
    (extendsPair: iW (support z) (support p))
    {a b: Col} (h: adjacent (e4 p) a b= true) :
    ∃ q ∈ support z,(q 0= a∧ q 1= b)∨ (q 0= b∧ q 1= a):= by
  rcases ((Bk p a b).mp h).2 with hab | hba
  · obtain ⟨c,hc⟩ := (extendsPair ![a,b]).mp (mem_support.mpr hab)
    exact ⟨Fin.snoc ![a,b] c,hc,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨c,hc⟩ := (extendsPair ![b,a]).mp (mem_support.mpr hba)
    exact ⟨Fin.snoc ![b,a] c,hc,Or.inr ⟨rfl,rfl⟩⟩
private noncomputable def volume (r: Plan) (q: Words 3): ℝ :=
  ∑ a: Fin 3,(visits r (q a): ℝ)
private lemma esN (r: Plan) :
    (∑ i: Col,(visits r i: ℝ))= if r.a= r.b then 1 else 2:= by
  classical
  by_cases he: r.a= r.b
  · have each (i: Col): (visits r i: ℝ)= if i= r.b then 1 else 0:= by
      by_cases hi: i= r.b <;> simp [visits,he,hi]
    simp [each,he]
  · have each (i: Col): (visits r i: ℝ) =
        (if i= r.a then 1 else 0)+ (if i= r.b then 1 else 0):= by
      by_cases ha: i= r.a
      · subst i; simp [visits,he]
      · by_cases hb: i= r.b <;> simp [visits,ha,hb,Ne.symm he]
    norm_num [each,Finset.sum_add_distrib,he]
private lemma djT (r: Plan) (z: Profile 3)
    (uniform : ∀ a i,mass z (fun q=> decide (q a= i))= 1/6) :
    (∑ q,(z q: ℝ)* volume r q)= (if r.a= r.b then 1 else 2) / 2:= by
  classical
  unfold volume
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (a: Fin 3): (∑ q: Words 3,(z q: ℝ)* (visits r (q a): ℝ)) =
      (if r.a= r.b then 1 else 2) / 6:= by
    rw [k3.axis z a (fun i=> (visits r i: ℝ)) (uniform a),esN]
  simp only [h,Fin.sum_univ_three]
  ring
private lemma e8z (r: Plan) (z: Profile 3)
    (uniform : ∀ a i,mass z (fun q=> decide (q a= i))= 1/6)
    (covers : ∀ q ∈ support z,1≤ volume r q)
    (strict: r.a ≠ r.b → ∃ q ∈ support z,1< volume r q): False:= by
  classical
  have total: (∑ q,(z q: ℝ))= 1:= by
    have h:= k3.axis z 0 (fun _=> (1: ℝ)) (uniform 0)
    norm_num [Fin.sum_univ_succ] at h
    exact h
  have nonneg (q: Words 3): 0≤ (z q: ℝ)* (volume r q - 1):= by
    by_cases hq: q ∈ support z
    · exact mul_nonneg (z q).2.1 (sub_nonneg.mpr (covers q hq))
    · have eq: (z q: ℝ)= 0 :=
        le_antisymm (le_of_not_gt fun h=> hq (mem_support.mpr h)) (z q).2.1
      simp [eq]
  have rewrite: (∑ q,(z q: ℝ)* (volume r q - 1)) =
      (if r.a= r.b then 1 else 2) / 2 - 1:= by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,djT r z uniform,total]
  by_cases he: r.a= r.b
  · have h: 0 ≤ ∑ q: Words 3,(z q: ℝ)* (volume r q - 1) :=
      Finset.sum_nonneg (s:= Finset.univ) (fun q _=> nonneg q)
    rw [rewrite,if_pos he] at h
    norm_num at h
  · obtain ⟨q,hq,hp⟩ := strict he
    have h: 0 < ∑ q,(z q: ℝ)* (volume r q - 1) :=
      Finset.sum_pos' (s:= Finset.univ) (fun w _=> nonneg w)
        ⟨q,mem_univ _,mul_pos (mem_support.mp hq) (sub_pos.mpr hp)⟩
    rw [rewrite,if_neg he] at h
    norm_num at h
private lemma cNi {ν: Measure (Profile 3)} {p: Profile 2} {z: Profile 3}
    (root: e4 p= 4060) (entry: gT ν (support p) Ml false z): False:= by
  have hz: b9 (support z) 0 1= 4060:= by
    rw [← entry.pairMask01,gC,root]
  obtain ⟨r,hr,allowed⟩ := aN8 entry.triangle hz
  have locally:= List.all_eq_true.mp ciV r hr
  simp only [c4D,Bool.and_eq_true,decide_eq_true_eq] at locally
  have hit:= locally.2 (eol entry (fun q hq=> (allowed q hq).2))
  refine e8z r z entry.uniform ?_ ?_
  · intro q hq
    have cross:= (entry.grid q hq).2
    simp only [jW] at cross
    have hc: adjacent 4060 (q 0) (q 1)= true:= by rw [esJ,cross]; rfl
    have path:= hit.2 (q 0) (q 1) (q 2) hc (allowed q hq).2
    simp only [volume,Fin.sum_univ_three, ← Nat.cast_add]
    exact_mod_cast path
  · intro ne
    have edge: adjacent (e4 p) r.a r.b= true:= by
      rw [root]
      exact hit.1.resolve_left ne
    obtain ⟨q,hq,onEdge⟩ := bEd entry.extendsPair edge
    refine ⟨q,hq, ?_⟩
    have ha: visits r r.a= 1:= by simp [visits]
    have hb: visits r r.b= 1:= by simp [visits]
    have hn: (0: ℝ)≤ (visits r (q 2): ℝ):= by exact_mod_cast Nat.zero_le _
    rcases onEdge with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
      simp only [volume,Fin.sum_univ_three,h₀,h₁,ha,hb,Nat.cast_one] <;> linarith
lemma dKV {ε: ℝ} {μ: d5.Dist} (laws: Laws ε μ) :
    c7 μ 2 {p | e4 p= 4060}= 0:= by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [mC (c7 μ 2) support] with p live root
  have half: nW (b9 (support p) 0 1) Ml false:= by
    rw [gC,show e4 p= 4060 from root]
    exact ekS
  obtain ⟨z,entry⟩ := QV live half
    (Or.inr (b86 laws p root live)) laws.eps
    (laws.mixing 2 0 Ml half.1) (laws.uniform 3) laws.triangle
  exact cNi root entry
end tA
namespace m9
open MeasureTheory bY eD dD
lemma bCb {ε: ℝ} {μ: d5.Dist} (laws: Laws ε μ) :
    c7 μ 2 {p | ∃ f,Renames (e4 p) 4060 f}= 0 :=
  Ny laws (by decide) (fun _ h=> tA.dKV h)
end m9
end
section
open Finset
open scoped BigOperators
namespace cgi
variable {Point Color: Type*}
def occupied (f g: Point→ Color) (weight: Point→ ℝ) (i j: Color): Prop :=
  ∃ q,f q= i∧ g q= j∧ 0< weight q
variable [Fintype Point] [DecidableEq Color]
private lemma bvu (f: Point→ Color) (weight: Point→ ℝ)
    (mass: ℝ) (S: Finset Color)
    (uniform : ∀ i, ∑ q ∈ univ.filter (fun q=> f q= i),weight q= mass) :
    (∑ q: Point,if f q ∈ S then weight q else 0)= S.card* mass:= by
  calc
    (∑ q: Point,if f q ∈ S then weight q else 0) =
        ∑ q: Point, ∑ i ∈ S,if f q= i then weight q else 0:= by
      exact sum_congr rfl fun q _=> (sum_ite_eq S (f q) (fun _=> weight q)).symm
    _ = ∑ i ∈ S, ∑ q: Point,if f q= i then weight q else 0:= sum_comm
    _ = ∑ _i ∈ S,mass:= by
      refine sum_congr rfl fun i _ => ?_
      simpa only [sum_filter] using uniform i
    _= _:= by simp
lemma crossing (f g: Point→ Color) (weight: Point→ ℝ) (mass: ℝ) (A B: Finset Color)
    (nonnegative : ∀ q,0≤ weight q)
    (hf : ∀ i, ∑ q ∈ univ.filter (fun q=> f q= i),weight q= mass)
    (hg : ∀ i, ∑ q ∈ univ.filter (fun q=> g q= i),weight q= mass)
    (card: A.card= B.card)
    (incoming : ∃ q,f q ∉ A∧ g q ∈ B∧ 0< weight q) :
    ∃ q,f q ∈ A∧ g q ∉ B∧ 0< weight q:= by
  classical
  by_contra none
  have strict: (∑ q: Point,if f q ∈ A then weight q else 0) <
      ∑ q: Point,if g q ∈ B then weight q else 0:= by
    apply sum_lt_sum
    · intro q _
      by_cases hA: f q ∈ A
      · by_cases hB: g q ∈ B
        · simp [hA,hB]
        · have zero: weight q≤ 0:= le_of_not_gt (fun pos=> none ⟨q,hA,hB,pos⟩)
          simpa [hA,hB] using zero
      · by_cases hB: g q ∈ B
        · simpa [hA,hB] using nonnegative q
        · simp [hA,hB]
    · obtain ⟨q,hA,hB,pos⟩ := incoming
      exact ⟨q,mem_univ q,by simpa [hA,hB] using pos⟩
  rw [bvu f weight mass A hf,bvu g weight mass B hg,card] at strict
  exact (lt_irrefl _ strict)
lemma aP3 (f g: Point→ Color) (weight: Point→ ℝ) (mass: ℝ)
    (K: Finset Color) (nonnegative : ∀ q,0≤ weight q)
    (hf : ∀ i, ∑ q ∈ univ.filter (fun q=> f q= i),weight q= mass)
    (hg : ∀ i, ∑ q ∈ univ.filter (fun q=> g q= i),weight q= mass)
    {a b: Color} (ha: a ∈ K) (hb: b ∉ K)
    (forward : ∀ q,0< weight q→ f q ∈ K→ g q ∉ K→ f q= a∧ g q= b)
    (backward : ∀ q,0< weight q→ g q ∈ K→ f q ∉ K→ g q= a∧ f q= b) :
    occupied f g weight a b↔ occupied f g weight b a:= by
  constructor
  · rintro ⟨q,hqf,hqg,pos⟩
    obtain ⟨r,hrg,hrf,hr⟩ := crossing g f weight mass K K nonnegative hg hf rfl
      ⟨q,hqg.symm ▸ hb,hqf.symm ▸ ha,pos⟩
    obtain ⟨hga,hfb⟩ := backward r hr hrg hrf
    exact ⟨r,hfb,hga,hr⟩
  · rintro ⟨q,hqf,hqg,pos⟩
    obtain ⟨r,hrf,hrg,hr⟩ := crossing f g weight mass K K nonnegative hf hg rfl
      ⟨q,hqf.symm ▸ hb,hqg.symm ▸ ha,pos⟩
    obtain ⟨hfa,hgb⟩ := forward r hr hrf hrg
    exact ⟨r,hfa,hgb,hr⟩
end cgi
end
section
namespace D7
open Finset
variable {C: Type*} [Fintype C] [DecidableEq C]
def xd (R: C→ C→ Bool) (b: C) (S: Finset C): Finset C :=
  S.biUnion (fun i=> (univ.filter fun j=> R i j= true).erase b)
private lemma cNn (R: C→ C→ Bool) (b: C) (S: Finset C) :
    b ∉ xd R b S:= by
  simp [xd]
lemma aw9 (R: C→ C→ Bool) (a b: C) :
    (∃ σ: Equiv.Perm C,σ a= b ∧ ∀ i,R i (σ i)= true) ↔
      R a b= true ∧ ∀ S: Finset C,a ∉ S→ S.card≤ (xd R b S).card:= by
  constructor
  · rintro ⟨σ,hσ,hR⟩
    refine ⟨by simpa only [hσ] using hR a,?_⟩
    intro S ha
    have contained: S.image σ ⊆ xd R b S:= by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      refine mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,hR i⟩⟩⟩
      exact fun h=> ha (σ.injective (h.trans hσ.symm) ▸ hi)
    simpa only [card_image_of_injective S σ.injective] using card_le_card contained
  · rintro ⟨hab,hHall⟩
    let N (i: C) :=
      if i= a then {b} else (univ.filter fun j=> R i j= true).erase b
    have bwI : ∀ S: Finset C,S.card≤ (S.biUnion N).card:= by
      intro S
      have residual_sub: xd R b (S.erase a) ⊆ S.biUnion N:= by
        intro j hj
        obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
        obtain ⟨hia,hiS⟩ := mem_erase.mp hi
        exact mem_biUnion.mpr ⟨i,hiS,by simpa [N,hia] using hij⟩
      by_cases ha: a ∈ S
      · have b_mem: b ∈ S.biUnion N:= mem_biUnion.mpr ⟨a,ha,by simp [N]⟩
        have sub: insert b (xd R b (S.erase a)) ⊆ S.biUnion N:= by
          intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · exact b_mem
          · exact residual_sub hj
        have hsub:= card_le_card sub
        rw [card_insert_of_notMem (cNn R b _)] at hsub
        have hres:= hHall (S.erase a) (notMem_erase a S)
        have hS:= card_erase_add_one ha
        omega
      · have hres:= hHall S ha
        rw [erase_eq_of_notMem ha] at residual_sub
        exact hres.trans (card_le_card residual_sub)
    obtain ⟨f,hf,hN⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp bwI
    let σ:= Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
    have hσ: σ a= b:= by
      change f a= b
      simpa [N] using hN a
    refine ⟨σ,hσ,?_⟩
    intro i
    by_cases hi: i= a
    · simpa only [hi,hσ] using hab
    · have hmem: f i ∈ (univ.filter fun j=> R i j= true).erase b:= by
        simpa only [N,hi,ite_false] using hN i
      exact (mem_filter.mp (mem_erase.mp hmem).2).2
end D7
end
section
namespace j8
private def d2c: Nat:= 0xffff300064001670004300023000a4000c3000e5ffff30008400487000430002300227000c300245ffff300064001850004300023000a4000c3001c6ffff300084002e80004300023003a8000c300057ffff300064001a70004300023000a4000c3000e5ffff30008400106000430002300146000c300245ffff300064001850004300023000a4000c300126ffff30008400548000430002300306000c300037ffff300064000180004300023000a4000c3000e5ffff300084000b80004300023003c7000c300245ffff300064001850004300023000a4000c3001c6ffff300084001e7000430002300287000c300348ffff300064000780004300023000a4000c3000e5ffff30008400106000430002300146000c300245ffff300064001850004300023000a4000c300126ffff30008400207000430002300306000c300267ffff300064001670004300023000a4000c3000e5ffff30008400487000430002300227000c300245ffff300064001850004300023000a4000c3001c6ffff300084000d80004300023006c8000c300057ffff300064001a70004300023000a4000c3000e5ffff30008400106000430002300146000c300245ffff300064001850004300023000a4000c300126ffff300084000f8000430002300306000c300037ffff300064002c80004300023000a4000c3000e5ffff300084000980004300023003c7000c300245ffff300064001850004300023000a4000c3001c6ffff300084001e7000430002300287000c300118ffff300064002a80004300023000a4000c3000e5ffff30008400106000430002300146000c300245ffff300064001850004300023000a4000c300126ffff30008400207000430002300306000c300267
def aGR: Nat→ Nat→ Nat→ List Nat
  | 0,_,_=> []
  | n+1,prev,tape =>
    if tape≤ 1 then [] else
      let entry:= aV.field 20 d2c (tape &&& 255)
      let width:= entry &&& 15
      let key:= entry >>> 4
      let next:= tape >>> width
      if key= 65535 then
        let value:= prev+ (next &&& 16383)
        value :: aGR n value (next >>> 14)
      else
        let value:= prev+ key
        value :: aGR n value next
private def dw2: Nat:= 0xffff8800217fffe200105ffff8802c17fffe200287ffff8800617fffe200a04ffff8802a13fffe200b86ffff8800c1ffffe200486ffff880805ffffe201596ffff880081bfffe200a04ffff8802a13fffe200808ffff8800217fffe200105ffff8802c17fffe201516ffff8800617fffe200a04ffff8802a13fffe200986ffff8801423fffe200688ffff880aa5ffffe201f97ffff880fc63fffe200a04ffff8802a13fffe206b18ffff8800217fffe200105ffff8802c17fffe203418ffff8800617fffe200a04ffff8802a13fffe200b86ffff8800e1ffffe200486ffff8801623fffe201596ffff880081bfffe200a04ffff8802a13fffe201617ffff8800217fffe200105ffff8802c17fffe201516ffff8800617fffe200a04ffff8802a13fffe200986ffff880241ffffe200408ffff880221ffffe200c08ffff8805063fffe200a04ffff8802a13fffe202097ffff8800217fffe200105ffff8802c17fffe200287ffff8800617fffe200a04ffff8802a13fffe200b86ffff8800c1ffffe200486ffff880805ffffe201596ffff880081bfffe200a04ffff8802a13fffe201218ffff8800217fffe200105ffff8802c17fffe201516ffff8800617fffe200a04ffff8802a13fffe200986ffff8812a63fffe201f18ffff880aa5ffffe201f97ffff8801c23fffe200a04ffff8802a13fffe202c18ffff8800217fffe200105ffff8802c17fffe202118ffff8800617fffe200a04ffff8802a13fffe200b86ffff8800e1ffffe200486ffff880ac63fffe201596ffff880081bfffe200a04ffff8802a13fffe201617ffff8800217fffe200105ffff8802c17fffe201516ffff8800617fffe200a04ffff8802a13fffe200986ffff880241ffffe201398ffff880221ffffe200d88ffff8805263fffe200a04ffff8802a13fffe202097
private def cxr: Nat→ Nat→ Nat→ List Nat
  | 0,_,_=> []
  | n+1,prev,tape =>
    if tape≤ 1 then [] else
      let entry:= aV.field 21 dw2 (tape &&& 255)
      let width:= entry &&& 15
      let key:= entry >>> 4
      let next:= tape >>> width
      let raw:= key= 131071
      let tag:= (if raw then next else key) &&& 3
      let size:= if tag= 0 then 6 else if tag= 1 then 9 else if tag= 2 then 13 else 15
      let step:= (if raw then (next >>> 2) &&& ((1 <<< size)-1) else key >>> 2)
      let val:= if tag= 3 then step else if step.testBit 0 then prev-(step/2+1) else prev+step/2
      val :: cxr n val (if raw then next >>> (size+2) else next)
def e0r (p: Nat): List Nat :=
  let j:= p &&& 32767
  j :: cxr 4096 j (p >>> 15)
end j8
end
section
namespace aY
open gX
def admissible (m u v q: Nat): Bool :=
  let e:= k5 q 0 1
  let f:= k5 q 0 2
  let g:= k5 q 1 2
  ((e == 15) || m.testBit e) && ((f == 15) || u.testBit f) && ((g == 15) || v.testBit g)
def diagonal (q: Nat): Bool:= coord q 0 == coord q 1
def marked (d k t q: Nat): Bool :=
  if t< 15 then k5 q 0 1 == t
  else if t< 30 then k5 q 0 2 == t-15
  else if t< 45 then k5 q 1 2 == t-30
  else t == 45 && coord q 0 == d && coord q 1 == d && coord q 2 == k
def required (m u v t: Nat): Bool :=
  if t< 15 then m.testBit t
  else if t< 30 then u.testBit (t-15)
  else if t< 45 then v.testBit (t-30)
  else t == 45
structure cZ where
  coeff: Dual
  toll: Nat
def bound (r: cZ): Int:= budget r.coeff+ r.toll
def value (r: cZ) (q: Nat): Int :=
  score r.coeff q+ if diagonal q then r.toll else 0
def dFz (m d k: Nat) (r: cZ): List Nat :=
  (List.range 216).filter fun q=> admissible m 32767 32767 q &&
    decide (value r q< if marked d k r.coeff.tag q then 1 else 0)
def evaluate (m d k: Nat) (r: cZ): Bool :=
  decide (bound r≤ 0) && (let bads:= dFz m d k r
    r.coeff.pairs.all fun p =>
      (decide (bound r< 0) || decide (0< r.toll) || required m p.1 p.2 r.coeff.tag) &&
          bads.all fun q => !admissible m p.1 p.2 q)
lemma dJC {m d k u v: Nat} {r: cZ} (h: evaluate m d k r= true)
    (hp: (u,v) ∈ r.coeff.pairs) :
    bound r≤ 0∧ (bound r< 0∨ 0< r.toll∨ required m u v r.coeff.tag= true) ∧
    ∀ q< 216,admissible m 32767 32767 q= true→ admissible m u v q= true →
    (if marked d k r.coeff.tag q then 1 else 0)≤ value r q:= by
  obtain ⟨hb,hrows⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hcells⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows _ hp)
  refine ⟨of_decide_eq_true hb,by simpa only [Bool.or_eq_true,decide_eq_true_eq,or_assoc] using ha,?_⟩
  intro q hq hbase hcell
  apply Int.not_lt.mp
  intro hf
  have hx: q ∈ dFz m d k r:= List.mem_filter.mpr
    ⟨List.mem_range.mpr hq,Bool.and_eq_true_iff.mpr ⟨hbase,decide_eq_true hf⟩⟩
  have hn:= List.all_eq_true.mp hcells q hx
  simp [hcell] at hn
end aY
end
section
namespace gX
def tK (c: Nat): Bool:= c == 0 || c == 4 || c == 5
def aVj (a b: Nat): Bool:= tK a == tK b
def C8 (u v q: Nat): Bool :=
  let e:= k5 q 0 1
  let f:= k5 q 0 2
  let g:= k5 q 1 2
  aVj (coord q 0) (coord q 1) &&
    ((e == 15) || (632: Nat).testBit e) &&
    ((f == 15) || u.testBit f) && ((g == 15) || v.testBit g)
def Cn (u v t: Nat): Bool :=
  if t< 15 then (632: Nat).testBit t
  else if t< 17 then true
  else if t< 32 then u.testBit (t-17)
  else t< 47 && v.testBit (t-32)
def aaZ (t q: Nat): Bool :=
  if t< 15 then k5 q 0 1 == t
  else if t= 15 then aVj (coord q 0) (coord q 2)
  else if t= 16 then !(aVj (coord q 0) (coord q 2))
  else if t< 32 then k5 q 0 2 == t-17
  else k5 q 1 2 == t-32
def cTJ (d: Dual): List Nat :=
  (List.range 216).filter fun q=> C8 32767 32767 q &&
    decide (score d q< (if aaZ d.tag q then 1 else 0))
def eIx (d: Dual): Bool :=
  decide (budget d≤ 0) &&
    (let xs:= cTJ d
     d.pairs.all (fun p=> Cn p.1 p.2 d.tag && xs.all (fun q => !C8 p.1 p.2 q)))
lemma eIy {d: Dual} (h: eIx d= true) {u v: Nat}
    (hp: (u,v) ∈ d.pairs) :
    budget d≤ 0∧ Cn u v d.tag= true ∧
      ∀ q< 216,C8 32767 32767 q= true→ C8 u v q= true →
      (if aaZ d.tag q then 1 else 0)≤ score d q:= by
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
  have hpair:= Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ha) (u,v) hp)
  refine ⟨of_decide_eq_true hb,hpair.1, ?_⟩
  intro q hq hbase hadm
  apply Int.not_lt.mp
  intro hbad
  have hmem: q ∈ cTJ d:= List.mem_filter.mpr
    ⟨List.mem_range.mpr hq,Bool.and_eq_true_iff.mpr ⟨hbase,decide_eq_true hbad⟩⟩
  have he:= List.all_eq_true.mp hpair.2 q hmem
  simp [hadm] at he
end gX
end
section
namespace gQ
open dD Num
def Nz (cache: Array Nat) (i: Fin 15): Nat :=
  cache[i.val]?.getD 0
def ayu (cache: Array Nat) (u: Nat): List (Fin 15)→ Nat
  | []=> 32767
  | i :: is=> if u.testBit i.val then Nz cache i &&& ayu cache u is else ayu cache u is
lemma aKU (cache: Array Nat) (root: Nat)
    (hc : ∀ i: Fin 15,Nz cache i= je root i) (u: Nat) (idx: List (Fin 15)) :
    ayu cache u idx= zH root u idx:= by
  induction idx with
  | nil=> rfl
  | cons i is ih=> simp only [ayu,zH,hc,ih]
def Mr (cache: Array Nat) (u: Nat): Nat :=
  ayu cache u (List.finRange 15)
def aTk (d: kD) (cache: Array Nat) (u: Nat): Bool :=
  let v:= Mr cache u
  if (Mr cache v == u) && lB d.root u v then
    match Xq d u with
    | none=> false
    | some l=> ((l.u == u) && (l.v == v)) && ayD d l
  else true
def a5G (d: kD) (cache: Array Nat) (u: Nat): Bool :=
  aTk d cache u &&
    (List.finRange 15).all (fun i=> d.stateBits.testBit (Nz cache i &&& u))
lemma akV (d: kD) (cache: Array Nat)
    (hc : ∀ i: Fin 15,Nz cache i= je d.root i) (u: Nat) :
    a5G d cache u= checkState d u:= by
  have hp: Mr cache= kH d.root:= by
    funext v
    exact aKU cache _ hc v _
  have hr: Nz cache= je d.root:= funext hc
  unfold a5G checkState aTk a5L
  rw [hp,hr]
  rfl
lemma bS7 (d: kD) (cache: Array Nat)
    (hc : ∀ i: Fin 15,Nz cache i= je d.root i) {xs: List Nat}
    (hv: xs.all (a5G d cache)= true): dK d xs= true:= by
  apply List.all_eq_true.mpr
  intro u hu
  rw [← akV d cache hc u]
  exact List.all_eq_true.mp hv u hu
end gQ
end
section
def P8.y2b : Nat := 0x181c046e0395d223ed018bb2238e710c062e5a134084f00ba8199da13679fffaf980b5d91d1ce21802bdf008bcb4268109d934da6993ca0667684d9e7ffa028a84e81b5e993f345403fa804bf40c067f7682d08f9d0133b2acd0040ed156011bb3706691646766ea804be40009f2100c3de000b7dec3a9692c8023f7a4046ff5b22fac05eeda74db53c9783a5aa6b45a2e0bb2ffc36113382b499b640327005fbe35008fde8185c044ecda06b10159faceedc025f4ae82ca035f006204a1e6a6df02dfb9d6180a7209bf68201f50af80f1c041f82858310c370b4e6df36db324ba21b36cf0cdb37470cd2bba9f17052b8349e05079f4100019f02e7e0a120e239b6d2110117de804fe8bd00fbf5a24027e00af81011bb6049080a0fd5694e84d7ea012fb772b3a66c958043d54ad5e54075e7ad933c51382d684f39236723fe2c82bbe2a129d50097d1377590043e74d52910201a8047ef4058e0357a800e5db00113809dd9b8330b77953b4e18f741e78037f09a064008dcdd3f5934d7f71c463174e9b66020774c042fd55e0fd580f7d104f44ddd65d4019fc6a011fbd016380d5ea000bf016fb600227013bb3706616ef2acffc7237318ba74db300e3b36cdb5a3258e2c2ba5fab01e3a135c046ec025f56b0b92e9b36cdb374ea9ba60407fae44474f71b0be28121f1484d416bc004f806bc025f55b4a66f8037e011f647740bd6b620e5404df8ba17001c7374fd64d35fdc713f95228059e01c7851c000af3f5ba74da34684c4a89e8e9d33dc4f0095c04ef779672ee036ff366f8d37c93281a8037cd527ca8017e7afd6dd8a4d364b424989553fc54050033f9f9f900d7c200ecc90dddaa450aba01157d6f92a02d36d358033f8d6740dff4cd1fb237747ddd1f47d1f4c74758a739c69d44a12b900d7e80a5b0294c0dbc1f49fc000ff030bfd7f4b112213c035e80027f45007fcbda9b7c0b9e8a6e257a06012fe247087c4d1007dea1443af10141da13404af5f4c02ab0495238c7806bddba013fc951b70100e92b752aa0c27a011b8554b5254ce39e008dc027f07f1ac146b0016b80d1f9717e9202073d0a029d3ae4905447117620113d0108676e01c7875108fc5491c21d095808dda28510ebc44076e95a132b4008dd9b66ebe94b0e096191c638dddd88078e421abbb105d4c1064f75804be109f6da8065c025e0237600fffe5c1d4e82c749cee048013f00025f6c548e05ec00b7c00a010f00978043cd6748016fb3019bb2ca2518d32c02b7602d7ac53a7401b7c114971397720033f7a013ff1ec32ab14ac60067c0afb12b60067d0047dbf5a338dae8911d1f7747d1ba7334925a44a0e96fdc70067866e91367336c79b05a2fc08170b803eed0183983dc14bf82fbc09d007fcbd014380e1c09ae0a17659f13c8928d51403ee038f014fb24d1a3160643aad1a340a15268c529ea7e06a8b41406278168331da426467c9f950d7fc410f342b080127c053e0227027bb2e191041480177804ff011d277eb2dea4d055820323d5d1d027b8085c913bef3d4507f3a5584a02ef009f803bed4440702038285da76ee019f45bad80b1c05ae7eba74c9027bc7004af1c02439a2e9969e5253d6e03a702fbb40e4ee73843804b78182091dbc180027e8a0fe74b87fe130aa80a1d98201c142ece76ce019f4502fbd1000aac37a917a2818fb09700d5e02df00778057c204fd679bf092b819233cc4c33cf5140a2e1401ff2f40c0e04d7a44fdc601cf01df8205c9c52480c1e8bbf0303b10ca70b026981202801df3a008a569b4a75f48c254ce30d9cf79ea2815bc01bb73009fb65802fe0647007fcbda917a28191c01ff2f40f1f4aa745e5480b4e00ff97a9540bcf5161a8ce1ac00a784d802bc045e02177d1f333467866df348dc02a3f8fa12f802be10e05ec016bb2350087b29d41ed0adda7d19aee0b125484bc9715ddc94e015bd3a748a83da309d3708cbc3a8ef0085dceece41fd2cde10f7fb2aa42084169d0037de282f68e774f5ddaee241c36739bddcd38034b14713a36aa001f7a748a83da30b3676e00a1e20b1c01decb833000bf843ff16c443e97ce140753a0b1d273b812004fc00097c0c8e00ff97b536f8191c023f7a078fa5f3c86c14068e8a06ff2030724f3930e400db8db7cdf50d5c041f540a8e1401ff2f40ffe1558a5630033e057d800af6bda0067d0047dbf5a338dae8911d1f753e8dd4cd24931283a5bf71c019e19ba44d9ccdb1e6c168bf0205c2e00fbb4060e60f7052bff3bc245f022f81ddc80f1c060e54d6e099768349e060828f88916b8924c4a0e96fdc70067866e91367336c79b05a2fc08170b803eed018388a1fa81e5c808ddf303fbb300ce8388e0183f70885c14ae0ea74163a4e77024009f8001fe777a808dc03366a0171472125d3a74d6b8fd580f7d0b1ed00efc01ff2f6a6df950d6f61894e902b0021f02bec00579ad0033ef4d4051ed199ec49b19568cab127f3a016de344f785010bda0307c54197e80a3fe8065cd60920086fe8067c021e4f28e42492409cfd55d6fd580f7d0a7f4d004fa2ab45d300f78043db0241c7a00bff86ee298071f00043f1500077f1e802fdd3341335824d3bb5ce1e8f904d8727251c6db36cdb43ddce30203b426a2dfc40fe13409ce030701e3a011e04eb4013e8bfc
end
section
def P8.y18 : Nat := 0x6012fc0901f3b4094eeb90305da5b3c51a67ed0b667437bb0097c03fe12e727ebfac933f07008fcd3146d4023f009fc138e032403c07738118dff00ff84b9dbf5fd6d266f7067bb10a69c1faec8b9b00fbb8ddde6c070fcd58dabce9a037f9229d7400df8121c122fd59173601f771bbbcd80c1d5e6ac6e73f8c60a1b66d03de017f70021f067bb13155d8033c02fee40077c2c1e050f0397b576201e3b10d6de36c10cf1b41e3f0043e0fbf0bc03c72016f67c07af8007de38100e1c044e019e29d19bdc19eed6845909f1c102e07c7645cd807ddc6eef360507ff20c54cf1b41e3f0043e11678e00b5e0d08176edb0e444405aef93fafeba03ff9a1184ae964125024b931956852dea3dc65144d3a67e998cfd055faf9c009780e3c015ece80091e490183b11202e7690a7b7e0377f3423095d3068405872632ad0a5bd463e31b0f4c0044e1619939f38151d886b6f1b608fe0b140ff136e090a749e0297a206d7015f8199fa8508416b4e2a00a486d57306b680ff69320028bc6abd018001dfc4006dfb8f71355c1131c0205c8660a75f87009dd29203a7e25a1bb42ea851f6f26d1009f846de0d480fb0d0f900967685d5920bbcf5adbd6e996163fb22703be25a1bb42ea851f6f26d1912b68012f021bb31296d3789a4200cb99f2fd12015fc1c8186ed86c89a0227306b4e88e05a73009803e0387a4c802809bc8009fb5a8057c015ec05376f4ec10d00dbcec0065db80113fc77b2688040ed66c355a0207c2ada6f13480ddca00eebbfc5a24206a3b61b2269e59c0b4e6013007c04efca048f44030003bd93a08081daae0898e005f8053f0afe2e86870ba8eadc2ea85dfe48a6b441fef6a68b80036f74d00556881afc9ebc806ee1407ced893fefdada2ab00adc07ce0bbf018f80e5dff5f0da9678801404de4004fdad402be00af6029bb79bec355a01b76fb0d9137003f73b5fc8fe541918027cd5f391902679154d7da9678008f809bc8009fb5a8057c015ec05376f37d86ab4036edf61b220003efbd13638361c848e1751d5b85d50bbfca82fe046d0dd90407270981bfca82c95f3919022ba290022f6f5013ba5e8407792c2016cf0a108f02038071c0d2f4f9bc736715779bc041350d404c93e4db49b21c396b87c3ccec7cce888fc12012bf13200ef024f924f5aab4038ed44c10fcdd98f99d8f99d111f81027380fdfa8161fa071fc25df409a7841972b0adc52d64d14ab824ddbf8050ed0183b6883f6f8041e0337024f924925a5a5a600447011bd053edf0083c027e06f72610840c28f7f8240257e2c003bc093e493d6aad00e3b513043f37663fca01f725bcd5e6af3415ff5c1a0817ea0edf00a7f516dbcfbd797d01e3e2b009324ff6fa89506500083520533be5600dfa43be090095f8b000ef024f9201c76aafe22fdc014fc21dc056f01439306906039835a11afac10105f3d60047f0067b0135e1068414204710012f20ee23b1474ae154f0aef80f5fac0925b02494a35a492ff312fb827de1ccaac032760a05a02177ca3e56a8bf1e05ac4c9a5ac410c61dac4cab4b4b404af0e68b9a0afd2a08473c0b6ed19d42cf0d0b36c2b2f050b819fe43f9e7100b5dac8202c39e5c4379440e7a54107ff80ebc056f8ad7f5ff2a0d52aac800dfbd48049e8ad4d594052f069fa6990113c2de6c42b599202e72cf059dd2cdfc9e94000c7c1a9e175805080b41c11ae105ee506ae02d39a9f427ff7c218db007782f3f1490183b52a2eb1af812fc086e02876201abb24094efeb017ba377c33dfe131f0def80b5dac406f7e1d417fa4ca013f854bdf25095b938a7f59a6c38f8353c2eb00a100c6f84bbc13eeaa50280d5d8189f15282fa78168506b2696b104c17f01cf89eb05f4e97891cc58700e783eb67ac5381ac069431ddcee013fba23eb800ef6043748083fc5dd1554044f12a721e856ea9e0086efe80c1c47ae09f76a242ab00c5dca1b03bc05c013ac025fe40e3bbb94f55a4b0007fcaa95534a942842089a100a5f93358a6e1548b5b21fa7e56061f010f9ec0bcad7cba80f5ee8089e013e5f59750205e236f02c3d004c1ff67f2342d83ff0d59ad028bd05728269e05e56be5d407ae90125f9b97d570102f11b7aa39f656012ff2696bfa482d9eb14e06b01a8f4757fb804fef8031f44182f7bb94f554545c001ff2aa554d2849603a9513704d00a5f93358a6e1548b6107878427ff8068c2f66995522d841e1e120f04d3c0bcad7cba80f5d2024bf372faae0672e0727086bef040f38033e926520015feee2470047c081e06a72480c1d889a357dd0c023e4182f7bb95922a2e000ffb4555947eb2b5f6ec0b02c2228916e8d4013bd359a005fdefe4c04bbd359a005fc034caa94211427816fdf2019bf00adc074e02571afb81c9c21afba01a5afe9207b7603a7a6b81ac068e39c062e7557080defc3a82bfa194027f75d6b7afbaa1a9060bdeee5648a8b8003fed155651facad7dbb2016111448b746a009fcad7745e365590062ee50de4cb404ef71a25a03378c76318e3b5880defc3a81e70067d24ca013f803bef5b0e1aa4ef7bb95922b100ffb314bc995a30900a97a228961d1c00b1db86774d3563248888b5c17f803bef5b0e1aa4ef7bb95922b100ffb314bc995a30900a97a228961d1c00b1db86774d3563248888b5c162f1b2ac803177286f265a034787b0626fc48e01abbc5fc4d4047ed8349102d2d25d539004cecd3014bba20f97a8821e01d7d2805fd8a9f25aa0bb0f62acd8cfec668071c96c3d86d77016bb590405e7e5c3a82afa49584fe2fc021e013fbe9c5acbf4086e9017bfedd904ae10f62574702bc700010f81c8019e9409bef9375f5ba6808dc0b8f4e9fd7cad27ff7d06151c800cf601cf64416ff05ff10960008f9008f8033d158dab010b94a96357505628f52d10ada249202176e19dd2cdab1aa9111933c806f76d8eb6c6baec0def18ec635a76037bf345cd07f8b323095d377922ab194132ef97ec6d12699a2c7d9803fef78aef24556020bf89f2b2d75d13f70e8aff0293a56ac01de0d2f268b1f0187c1a0b0708035f47b781fc
end
section
def P8.y1b : Nat := 0x3d600547ea6237052b82a1cb0ddd8033dbeb51205f22dc1a4e5a605035e9723cb240e6f41eb0c5e51e405b4ebd9700fbf14275e08b70433b100c1d83fe0387b0107aa09476f2550b827ff1f543c56016f4b7adb183086d018dfc02f1c0aef8bc48080c0efb42e303829dbe9ab800afb4920937a6bf80e1e05d70173aa06c7692d09a601160cf82cd039be04e78752d240a8e5a4074ebdb420c0dc1a4f041c7802bc021ff4d401bffacf80a5ee305fb969a0a55c64f8fa037e19f0b11808da20f86c899fb022ed0095e1644c0ee0936e87f85c855593287114d3eff5864a987df4958404cecaad381e00e88501bf85ee50247b789134060e03d78f82ae1fad91629d0151fa988dc14ae0a872c3870087c026240d42ea5540c0848fbfcbc05cf2019f015bf1385427a0f3c76b490892498028724984e46d5f6c034fae03afc712b4076d7078c3c72e3a03573d002b9db18ec6c067498033d88304c735873006ff0eb8bca3830e038043c81c06a25c02cfd70053d738fc3b026b81b5e31d8d81e55c07a0684cd3a014380b1cbea0171b8139c8199cc08abfc087b4c50c27db0073f8b881b41ea5f25f52ac4e9cb016a82d1c206f0f410ae88046ed6782cf0c02c7e6fef560287eac0e73da2042ab62f3d3019c019ff588196891000b78099f8b881a0497e802a71744ba8070f8a017394ff16437e801f7e988e00f9db42b76c059f8012dc0a2edcc4bf3606878c76318b38139c8199ca0c1da4010f20701a8fde9400b3e802fe0617e068264c0eb1cbea0171b8139c8199cc08911c0f6ef95541e155b1784916769b654029fc5c40da0f52fb1d084ab13a72e988e3a44d099a743f2b6c3b065069c5283a980bf87992d1d199bc3160600a1da714c09be17817856c039fe03afc7126831e1de004085975ec004ff840647a0f7c2112f625fc32252a15349d802cb13daf4db056f249b0081da93ff0f77813786f70fe2d6620c742d7f600c5041c5cbf6180a2258774a06aa17146004272c8ce795c41b0ebf2591fbd004ce6930a1de010eb77b0259787c5180109cb2339e724031b4e5741df92c8fde881605bfceaa58a0307834e2a103c038f083f9c8495862a934b2aa5c19f87a2e37862850050ed34015b17cacd60a313b81c6b780affacf6feda32b0032edf0e8093faf402de011fea02b774d6b393929645e0019861839019bb20257ea9e8704fb8391cc0a093f9103009fdc9b8660c27f6d0907d067e1723a78fa01b7e2514021e6aaceaa0207e5620056e403fd87e02cfb83a9c24127f0d2672001be010f0067ceaad9d013fb710ed0089dbc803ee0457ac3226a029f5707f1518781af2060c5fc5020bf16964604042e033728a6a5a4affffea2e2815fe0c884c92a18a9e6a7e317de40047ef5549200c7abc53aab7030247c0f5aab4038ed542e2896d029c037e25e8790ec8ac185270f009dcab9e13df806776040780010f9249316432906a2ff5d2a98f6b6680ebc2ae2002d38501d0defa0255f00d0e05478032790ab2721d91592e806bd884e013f004fe73fac0b7f0b249cced5624028757979200f20769a2414055e015fc15c4000ef008ff527c3fd1735a0427ea4e2f1137c802e7020fb0c3c023e013f004f584b8bd0a02674626030e82f64b163ae5c48f014bb55680a1d501a39b1fc215e15867ff5b8a0fe721af180c39b5e260f020bb0c5c01bedc508db85023ff40c4a0e30f9f2081c42ebf6f0b7643ec216e525553d018f802fdb80023fd406ef4dae988fa04e2a2b248dc8708c73a522b1b02a3b01beece2c8dc0163c8ab6dc46304875cd80f0064f250d38013fda83e3df33498037e75900c7e874093f0f7eb542c0a140b0a602d7661013fc3870e4d768065c090e60504aeca0058f8a495dffd0717ef4a0063e017f030bf4badf5de988e00f9da5a4e3c3dde1f886e1d2ce09946394327a02c0a62fec5fc04fb40b4e4b092683161c025f034b938a4924b225a5524430af67a9a23127adae98e940d542b344b4084fd4934b3841df1492bbffa724b8a9d04e80ca8e1ea4d34008702bd9ea688c49eb6ba63a503550acd12d0213f524e5bec6b7a0e283f9ee9562abf0994383f9ee9562aaa4d34009f007f8037e753e13125b10848b8649f249eb5568071daa93f6896d107e90097c037eab701604e1b7f022ef280076e0a677cad8a8bdf4804be01bf660a8c3816b9bac92d542cc740f17d01abf15019f9fdb702e0f458260a57eb38028027dbe010784d8027f681940e5f8053f0019701abf15019f9ec03826fc0600077b27410103910c0960a3b781b45c218557c0f6e4924c3d24b4202a39812c1476c039f08d78173f021b9626d0b19c036ecab2ad19941a06c7a61049bdac2abe07b76924850681b1ff102dd70693925837ed0954da201ef014f99d2001038065c96969025bb404eee43f0155e490183b11217cf00cb8733df2adb71b6e800cbf46e2264fa38e38c08ee13f358576fc419eca97a09a58865599a06a72423de23c2a8262115b80059e94d74e4ba040b0adc26a4502bbba24056ed017bba217c79777c1fcf0be4e05eaa8a009f7ca6743f83f43ddfc4006dfb8f71355c1131c0207c0065c052ede26dc1214e93c06ef2381381298669320028bc6285d1de001108adc0011f2204135d3991d02bbd31d192accd01438109c90a00f4f1f43bb3f80419fcf0d1c3817aaa28027df1505f0583bc035f0e22da00ad0103aaccdfbc54247fc62c201c78cf4c62db36d66d9b01abaf1bc025a0ce4ac00a009f7ca00ef00e3a287e4f4072e5a4b5a10e76081b8f9ff8209e05e701dbc01cbc7f528e928163a0928d7e5306446e46c6bae06f7e1d41abb782d5b70bd7f596c8560a2cc766ce64c60193b0211e98c09e3c3251b601c3b01a5e37237fcc039ec01be41cb01b2b6ec6561893c2b0e38a5bad82c49500da8ea0297fa00bffc12fa4025f011f803bc093e493d6aad00e3b5527efd2da123fd0097dc06580047fc8419da4ac00a7b254f7edee1b80023fd490183b61ab31c0207c01fdc90a792e0fc
end
section
def P8.y23 : Nat := 0x15030eeda6d0f0381e0a40c3c0c8e48a221a3cf930cc900f201ef8081d80c3e10023b814dc094e1df02f01e3f2a2f7c236e0317a00fbdd038bb7a3988e2ad9eb7c5f5b6883504883a2cf40fb76cf5ba3b3f006bed8465e80076e07274e7580f19bb8d11c142ecc97c0016544d30ed5fa8130387c8ad3820e1b265026789adc1acf2144f8002decb43a6a98b3a041670e0af4580013fe4d8078fd62ca6e068784f93e014f019940a785a63b4052f430fa405ef0187c20028383092e9cf78e04405130dd817f408ffa2fd1cc4e55b01abfd6da1130b383fd25d0de5e18deda20317a00cf90009f007fb015fb52546878b6f57078053fac0b7e8805ee022700da0843c0479c046e6312861fa428351dbdfbc9528586f7258748000af68624200b3411a40200d1e18a61fd1c03df41aeba3a5a00db0c93c17687936b30089c052f0889721c54d48edea4f92a56c995ee738866c4737212189506a040ec575d1811e0751372b5494fb3b2033b80a5c77ad37f404cee34fb0068f0c530fe8d443d0fd6f998840296586b9cc572bd1a3b020480033c8edea4f92a56c999a3e738866c473700d4b43c9ff807b73d409cf00bac00a8fd5404e0e772c062ee34fb0072fc97d415f8027cd5b5f8bc81f5da2e284008ee053703d3cf2be8241d07bc5a5823400b350c3ee017f04338bbfc092e033702bb94e2f90b41ddfbd4402f70a380177ef5100bdc074e01f704ef8a03c0deec8201ca0140aeed2967abedd96007f2a883deac500fddb4da1e1e741312c82011bb2ac89a02f735801a3b29dfba2dc603877c4c01fe8b74d40bfefe396074855f4145a4b74c471d629280bddb6b1405b724224abb9c0defc3a8267294ed05a9d3a3cfc37e0f7c4cb1545ba510f01cd6d4308ac38941ccfff743a3eda4de39ce6af36011f00f7807ddc80487302813ea26987d27e84d0463e29b3a7835bd6d6086f0ed025780bfdcf15cd68203afeb91201c0f4f3cafa0b02e7a4014f9d00cfc1f20ad80065fe81c13582d6027bc0d401bf8ea48ba9e15ae038faa90179d171420028700fb814dff16830c826e238f100d9a2d06f0029716ef4832a5641541a2e8b668f41ca0516fb6851743bd194017ecacad02f429aded003a7e55f1e010bc813ac92d2d6560d7c7c824824090ed238c04584ac13582d6032f8cbbe1cbf0363da804bd70c541fb566bbb80609da0a872930d8c39b1c20440e3108b2079c04cf86458175f15a5af9105b3d628046f02c899c738095c86c2175569792807d5ad834b405be01df841a2cd7440417e23ae38e8175d8a017fc5c0da8000af8040ba089d039760190a1788722db46c184a80e14fea48ba9e15ae70a522fa0535bda007aeabe3d70d800ad655dd68916f2e61ad77ea48b59d10105f88eb8e3a05d762805c81e70133e19174d8b68743580df43e16ad655f28916f2306aa42ff3bf70c8bb56c5b43a1ae06c3bc4000bf65656814897c1f4007e038200cde8023e014f2c891133e28219c066f20129d80e5d9c4e03a6ab00a5dbf83c051fada158a1de4575a57d35bda007aeabe25a5b86c00081efe6a868bc0587042b8ef7256f771545f10fd31d340dfc1e0288233c9692d187ae05681c8cf25a4b461ef8a0587016b8057c041e03a7712a717a83b84404ef0068f0f60089e058073733b774011e876c70503d2c7e208f05d7bff9c05af70a91436e422039e3e922697f5f2c0071dbd3b13807ceda0627817c65158b05fb6752b56545b021ba424b870fdda062787568875c160e0bb774da700705d3909a0810c76f4192e2b8ab51601af7f97f56013f8281e963f6035777402dec021ec9af9340c88b860e480c1dd369c01c174e4240db408ddf13b564015ec9af93e402374b3b1380f2f5866e9b2b58687568b35eeb1347e7105ad520e0284201016dd9b678abace106eaa43671ce00bf68033db348b7c987e0a9872d916d12ea02cfb584079653a0257e21d3fad520e0f624ac20950022701cbb36cf1488874d110d5567d10ef8cf6cf445e18049ed2d7c882d9eb1402378164d9c738095ee107c3d17521a21d7039b8119c0e4e040774ce3be8e1f00500ef07a12009fd8a5035804065f80147f10f93548ba7b21082540089c072ecdb3e874627ba5dac37ceaed00a4afeb016bb3c33a836059354a6ec0b1e0c0fe40f3ddfc10c1e28bd053f2a500e9c01be460051ed0685acbaa899d806aec0b1e0c0fe42b7c023ea8187f15fe904103c5b489644a2d1d5b4fd5804fe0487a008f80bfdb07c8046fc9b801dbb68052ecfe241e3f28099da5afe920c244a7f706b7ad26c29644a869d8072e055f051f98d12f140c3802fc031ec027f025fcfc86013f956aa05941f6b180a0267696be46538d1a10fa800db4a685adba0407fc86db0d08195e99ac1adee19f2ead50d3b00e5c0abe0a3f31a25e28187005f803fcf900d1db806fbce97c031f0025f8507daa19717a9326c1f2569c68c446d9d89dfc1923e059fc34078f509670d4a950173b13a6d00fbf619ab5c2c0bc05d78075702609b400307f7100db80f5da03b76e2274c92d54900c78053f8042e2b4701dbb137f0680ec48805ce049700fbf1985c0a8e1605e02ebc03abf28d021e02df004fe07bf36b3c24a8f76058f0607f20e5c03bf00ff8047d5013fb40b0e018a9b4c925aab7f000318a95cc062e016fc002bc0b6e7b1889d8a30092b405cecdb3602029f64046701484f00c7c0097c02de5f2281c5c9e9d89c03f76d135c03bf20c7e0c0a3e02ff64046701484f00c7c0096420897640597a4278063e004be0407e801bf68083c037e4009d7032bf59ed7c0bfc
end
section
def P8.y24 : Nat := 0x38010e63a0e18b9c18507849438631012030b4c0c282754254d384f97b8c1da8908b5d10c0942a3abcfde038620ee042022840c12d61089951d704949916186ea1d49b197d0b1e48e3fcf25030441892187077f3f9f8628e0818260850c2430e1426beb6b0220baaa9123e2c30c710352440d2c3f110b1d5182d28e090605a60c7f015f87cc21a30204c3822c4cd2c30b275273d305f90e184346079698185998598812087d6090fe010a2204821f7c5e5843f48e1928821869610e10210d148a4485ca86161c9c027e6286de858f241c5f5b581105d554860b05e8881a58439fc15848e081b7bac584a02020eedf9148b0435fdc43b5e44a8ae3beb0c8c84410c6e44285830f8b1912e229e3da6c38309d30b101748d31b0e758282571ac68448fe3f067c584122c87f0f5c967f9b4b0aa3a0639fa4ee9bb08335383c1c990107438aca930e15110431b91162c2d9238387bba11c471870549861ae917fb6ab05877f28c3c91c7f9b4b0a0608e7108afb430220b0a8bbc3438d87c674845a5604416151778687060a0e30610e1843454338c961c378865c163881a9220692831d1722084a27e9c284de87024a1c31c3071932369602cf63e160bc6c4ffb38492bfcfc3147040c130428617f0be83f803d9b05bd0e12fe613a7a9020656e6a42025fc3e0458e8c41a30a0869c08830721595810cd32486981028166668692e0f1c7b20225d1ee13534b0c2c93c58985b1e7ab86d41d81e7f192b5848e0821f836643445045c9082570ac58411208db083208251b0c48dc19cc5860de12382093c4e7e4acc0e322c3829541144cd043490838a046b4644d583f90202c46223e141fa5365861860c2a930e0a930da583f9cc484822470f1610f8d3083182c342d0e76961f20f4005818508225622db260a1207df0f77e9c1c1617fc21822e1517471874a0a108b3c30c247f87e81e1e347c50c9838614908810604159a1c56707116f50d185a587051506b927fae15141c7cb0c17aa08a1878a08c1fe685fe461e5820849916161a021364895ac306c987e2eb07413f0ea085f4d517bc3a8217d3544cf2312a29723ceb27b43083e4c3c5506a0782a40ae78608115287f018505ccffa001617d2453dbf452e99857593b0c30b1614161e16141c305959c186883e8a5dc3ff18b0a0b0f0b0a0e2b9f8d184e30a91a9144b084186163140503083e0ce8c105041419236972c3e7a28a8210650c05f83c46aec511a39c7f56e6d9f1748a9608f6bdcacea8a5d330a39fc0206ab180b958917d2453c9f23265d039190220d3fa6efc4f1c458618a618d9de62236c5d53897f888a1fb8a33e16646ddedd033f238573e584bd2a824433df7360283844387830080d8b0a2ff8704420210808e14564c31071e3c7c499da1e3a7869c20430608410fc0437aa148aaac16c9327292226f77109b7052b9104b3c1889de607f07107f97141e7fe92c44111160c2b14083f67f0fa410bb452e99919392f36d08244282ee2109f83089dd829582a1e0c29eeacb061448432d485bbc55df875c6dbf9374e1860905019a08c16567061178f0407867fc9954dd0a74d8002c40729f0eb4c3072f2a9a440874ca489c3aacdd2f0a101d870610aff08df43a60467151071fc2a6a62549fe7dc6726d83848c1c108104a0641042570e2f1e080f0cff00f62ca0a14be28383050270c2a46b485d03d34c3a0a0b0f0b0a09631f07e9949138755fe142709115b8360c28b521d5dd0842a43380538e4d40ec28170e2394be1f04115545932a3af8f4d0418538ad045206831428b81481708312c369618608ad1a14f7f2910b6da0b29144acbc4a91132a3028bfefa0914cdc270630810c480d22c32b8be29150a454883ac1dc9a121f8bf06d4d04c43a36305c5d4849fee5068f24f133f9feff8d1821079616de792299618c3049919161e7055556e6a54881fe3de07021c0c6b30ec4c2e883fc8423fd5214e05b218b987b001783ea8e8188c82e4a8ea5fcd0e615c7c14654c9e2a194201ce011d89300871a382e927444ce0a4a12383f63a0a3a78010c00281c3084040102002445b20820840517601f6f0030a0c0d95c4fe79d199e335e72fc3e2186083c355e139b6b74b070159b0740071f27859224272b0c38684da1da34927444ce0bf97d8a1451a31811c0005000a8007024be688017f1a1735595fe6b50d503c7e0430438c6d1e1c64be9ee15084b3d9cef21c12e4d91141092ff974bc30b8ab0472be54413ba1537e3ed87a4f089c0c24eab2bc1e48bf98a2a220e08e0861a2c1a328ab021821c4c81a13242bc615084f93244a8e10486fc5600f000211612e983c758d48a8261eaa022e48a149d99e8759c3097af624128d8694be1f84161fb804a0661816222a030ec91070832382ca29de3d0cb0b222df5058cb86a80523c3074985855ced1d0d2a2257f9a184043ebb5c3f29a43e18604225010bd48c89bd1d0d3437381710b4920830d0e0410a524dd304ea844ec89112a530afe6e1f951a9103efe8914f6fc01e0c264841823ed11d4ea8eb92450b3205a4b902e1055ed5a306870c3067b7e0b45d693860d11077647200c53fb3d32febb62ceaff26841668919199a13a68a8c174ca3020a11c475f62c1869d1482257afc220e450c4cb0b147082421c31b3470838395613d6eab2b836a88314abb4ed044ac4f8e7f844562f0041361152304cbb146b043ddd60fe56406a03b5026160725041e41eba24c9fc3b0c2130a2ca87a1840c5c73f28283ed17ba20d8acf891a741f8608513fc
end
section
def P8.y2e : Nat := 0x15f40b082dc910309e1c51848e102914e73a65232547c1105464f141e9710585422465098505878686078a30a0e3d55595fe6410861cf2c3ec0de7830b0b0cf3fb8507702062882a343092d382bcc0942a2eb1e3a3b2c3040d2c21c30bb4a81118518405351cfd859d8a01a042197a5d2b3f5111488361c8e0c8cfdbd79b6f0c3ec0de722c2c33cfee15adb5104108624c2b7f7615cb15281be9a46042891441820a182cc279d2e20bac6a45e2d312c282c2b2d9617d2453a3e9a4709b43063c577823a5c41c49848a0859614161a30c182c284ddc2b559050b91c2929e20208808230596989619c5092256b06cb060b0be9229edf8808220224645870c3091815092256b06cb060b0be9229edf915e9b61595c4161715ee9a9a1126189f98a9860a18142ac13ec1d4f05035d4625367645e6a941710585c57aca615db3226182860544b4a3f51894d9dc1e9a570c28e01a4f0c30c247061c30401770a1064104a3618958ab4a3f5189c2e6450c1322145c31c48657105867299a38a3069610e18430497943a1465ec98ec4a4d72d6b0c30688840823870a0c102082184084ea0414085a908108191c30406bc92277ebe0d0a17b4ae18404a38109d20a2810c204508961820451c2c2840840c8e18389fd5a6e6a12bd5450c1a6b1e184504a361a36f70b97c1a6e035dba89141f5c30c43e687176068765226961c18610e18410614161c30a08c3068230838a38c184728f0d8b04e90f9242ab9d841492107d70c310f9a1c5d93f76522f1218610e10210714159230c30c3a7022032ca08c30615b3342a8a42ab9d810410cb024bc8b0b0d2e7c608249083eb8618827cbaf2a4aeca45e2430c21c20420e282b24355811071411860c2b6668551485573b1af052291e68a49c3d3fc2c113df42276107d70c3104fba656ea21861041d15921aac08830228230c186a56a2f9241e3c99d8c0861841859224272b0c385843840842658438610948116f09cdb5ba3443a8217d2c7c8a00ace420820fcd1459ffa468875042fa58f8c707f7c148a468bde28e849e145a70f16570cd0132c8b9594227061c304c888921658489e876ea285451252291618db088ab0c3868e28810aa12722508872b0382b1f3b42128c9034c881c1c58858a1e5411049e124881e251e6c1270c3868e184084184949e1862849b9230c30228c30228c185278e16123e7470382b1f3b42128c9034c881c1c5885b8780808a7a088921648592280fe28795042087d9ab4e51a1a687961851a12546879c24684cc8479c41d78e046bc148a468bdec3b0b64c16182a2d8211bb51120d120e16343820c5acc04113244ad876154b0c182c304a4b0e33fe9b2437b488895c40a8a5532aba3ac9d86182a4c3c2c2838616380dbdb03e563e86420410909f02105aa4587063aa2b0565871d197af67f9f102a2954caae8eb2761860a930f0b0a0e182aaee036f6c0f958fa19081042427c0820849b0cc2e755c81264859270c2e582211a61e16596c44a44883054585248d107bf2025dd2412ce4647c705d2789021aabe4b0461cfa7060a181072566455ac1879c1038d229d84205841021041862458595265298796959c30e2860415191428610c1a584307974a8e30a2821a5878488dcaf06470616191c1870629020279da43c3ee48ad320a18107e50624486098a941ab91872770e09aa6d512c24e0c2420b18600b67471848e0c3c2448c96aff73b0464d02154c78616082204084245dc20b97157b6a5d5dac30c3061a084385774512165c70555d21125484bec198cb8fda43f1c840821ba489061a48810e0d3ec20b8230411020421249a08c2822084cf95a446a1c828f8e1821461861821c30830421c2860a2a242cf1811411458ba422547101133010420e1878e022760cc6b502358d79f2582125ed21f8e420410ad20811c244830d2440b110811424308286e42cec14d49a1512c21641d161c2463535843466584882451aa08c18552c1a4600cb75da5a4297c120fa5842e6860210259a1a68589822860409f729546c227786539358416a6121caa1600ea7c70c1de98a940dbf5b089db38115d0dffa747da06cba08c18552c2760c846889d829ad570e09b609168c8c8ba49148d4491231fb4852fe158235854a0b08294850812cd0c2047142c5024acc0827f028d844ef01eefd38382c392b322ad6123820e7e93b020821d41d9dba4b7f0fcfd9c1689049f98962a5057dc747082e38840810848e11a0960973d2442908720a35292830421021460c283c30830c48a043cd090b3c61861632ecf1471010d384041082841878e022760cc7538208d635e7c9608cade0c143020a4522c5315284073bc6173aae34c92f6184848d30e0444e96215848b0b0a8b0a4470b769612382347783bd315281bee15499eb9510e41450c10512166043081f1c148a248c30c246c68e2821678904216487148845ac13ee4587949a9c1046b493933c1de98a940bf44b4225675f4875042fa58f8418228c08429651aa63c2093c28b4e122c3e28e9156184744116242ca0a3e2b5111245c90e5613c8f16681082d522c382098782b2441c11068ad444490b2c24501fc0840287e8cae849e145a70f1f1474796cb0c24222e565051e30c30a08c0114f09e47
end
section
def P8.y33 : Nat := 0x31612cb0a8085ec3015197c04218d30a8084e430c058d500bc254112ba16c58517fc1e4841e564c31071e3c7c499d9ca6584245a58438610c2d4c79c30a08a08a38c185d280a29c205de4190c85ea0d1f18285ba420195b4150a458582c19a21021021021060d4615148320108c34814ae885d615010bd8602a4a267cbfa70c15d2174127d3e220e08818c30a302283893801ccf06c97d4d1a22761042b2c4902104922861a1041050428ac18612c30c1c30c2736d6efc9854042f61048ba0a7c186c22e5b648b6522449843861099610e1841e5aa5a888921658489ed3dd91b130cb59d9854045704c3a01395c5ac25478c2a022bb6513455053c08208a5b5b42d8b0a2ffc5ac24441c08c208d783e312cd111242cb091407f73700469911242c90b24501fe1666e6165046bc15fa86a00b21081973726615010bd84122e829e09285e5e575c3381187c2816154a8697cae48230a08a0e42e44126d0208193bc191c090c6e05885aea8a4e9858706191c18585864709142aa6820851208a282084681e9c407f0c306454506161e1430c182e4840841210216221020fe8d22225603f8618322c2c2c3e3860c17242042090810b1108107f36424444add85c3ffa6c90ded222256164828e70b17a2a2af1c1856486191c245da208512085120846846ac108ffa41a27c9062d3756765fde53546879794961044361d9a3861086a8c3880859208c28228556321a281c191f68840870884083ff35149d5848822d742e4a8bfee73a615010bd84122e829f10362b082c2a021390c342b513464f1f263f5c32a808aec29160d05414f02440932262ab4d3abd10e5244c2c2c160b1111242cb0908d113e3f0c42c4038d91410b242f444f8fc10811cb58c708215962481082491430d0410820a08515830c258618386184e6dadd08215962481082090450c3410420828214560c30961860e186139b6b76107190499dc2984386109940843861088a864d6ed1a2a314c4d13875a998a61e161e2468c9e54155f061549858261a34fc306c6107c05db210438220630c30a08c28b1ef5d3c3ac9cf1284c347df0eb5377cd10ea085f4b1fd3460638e3878c0a9610c3b2e3c3cc8e106147144cb087141142187cd0d3452ead0450450ba26cc0d08ac1982fcc876790c30502a2820a2d9294410410c20f2421020814eeb9244ef3443a8217aad48778f3e90ea085f4950fba152fecf4ecea5541140291e18355471471410ae6690d644ac29f082820a0c91ab351078eb1a9150e186162c3430870c209920c91be30924539ffb3c68c38260c40470a2b2618838f1e3e24a7dc74f0d3840860c1082106122c30870c20f9612f4aa0910e69e028360a560a87830a7bab2c0c31448432c6bdcd32a3afcb8e08130a0f092870c2ed2f192d574e8e13f3f2454506e97105d4891b0c30b1a161e1a161b1c2867f47f9a1c3142082831420c91b83abea2d0c22baaee09150a09944a0421c20420c48d14289613950441a33beec20c8d01f7d0e18a10c10418a10648dc1d5f51686115d577048a8504ca250210e1021062468a181914209ca8220d108170b73d9654107c904298a4b82b912531d8b9169f498522c1e278a46452a5e9057d6647efa1c31420450820c50b2638e34b0be20a2e8e1c74f0d284cd0e3034a0421c20421820b0c103032283dd4a91040b849fa85ebb2ca820f9208530b910830421b2dd60c2810c204274e224a60a560a87830e1c2acc8fdf21058a10c10410564c71c69705051747048a85099a1c606940843840843041618206058704292488205c29ffd76595041f2410a6172210608418174b052b0543c1870e156607187b43c1104141923696c50a175d6352289a13289610e102105c9675a488464e31fd06460cc88304141f449132e971058548d61c1c306104169b189610e185e886181aa62b0c306793e470d932ad42b290a20a749128a1860a32322c30b1834319507bc8c4084043c493396b1a91555f158af2453c9f2386c9956a168f1c414e92251430c146464586163068632a0f791881080878926604b58d48aaaf8ac579229e4f918322a28374b882ea448d861858d0b0f0d0b0d8d0e7f92b231bdadb0acae20b0b92351034224c313f345414301b15919df258281b6b39244ac8c6f6b6c2d1e3882c2e48d440d08930c4fcd15050c02e468487c960a099e4912b076a282820d0c28b0e1426beb6b0220baaee0c38386145102850c4b0870c21a342c3635161860cf07f92b8616b2145545c15a0a2a283428258e0eafadac08668eabb9950b0f0d0a25439fe4ae1862953e54a0c1051a088218dc88b18106060908301cfb29bf0f776ab05870ac247040e7e9d2760bcc5141410686145870a135f5b581105d577061c1c30a28814286258438610d1a161b1a8b0c306783fc95
end
section
def P8.y36 : Nat := 0x14a04294beaec54899e41804dfa4eba578681166409e08410202b46a9a40462f0f6aa261609b2c186725f6fe9a1c2a435bd0c0103f1f90c0a52a003a5a28244cd59f37cd349d0f0da3440a6810c44f0c5090c100bd7832323f23183cd625e8a64e37c9a57287ab48101418042ce1e3de68d0c1dbc824db0d2059839678b52821df37cc8e0838161278204bd1438fa1a085497a99c0a0fe8fd68534f698587061568320821c296b0f1c3061610482109121e504cb270bf15437001098702186141fa612104eb861d1426486c2940ec24818401b88888a3c48041c9c810810449847982bb07184802c60ede4126d870c30c3601a71ea48885954b8315745099228230b9c103de1060824573472fcdf323823c08741c50c3a1183210d9e99688a3c70a80c9072ad0848616c021c915cd1cbf37cc8e08d30d0460c240163076f20936806cc3dce08017db127d0654b83157450992343050e8d1c3086ea3cc2a766421b3d32d11478e1229281162c294928790ca01d8e5d0421743aeb2a82a90be9c37fb9bae346f6859d2f9a6a5260a7c9e0810c556813d17185d5d604183c48e146860619e5771a2944849b0c245870c20c1222666e4300c91210bfc3d34343712be9e0a313b8c8d42912c3be8b08c20cf50cf2c1cd14225812f113700f114a56a082f861230351ddd98104c0eec9e44cfbc61424c9ac83d0b8ac3028030420c3c3e2c54a0a3b2c8c2e3b1c8445fd1ab6e4f16091861448cce18617327e76653948c885f384bb827dc8c8f8e08205d4940b85178265b0e0913ce0a0e090fe17187a3aa515b4d5f7306970f4009983f147553d6ee3750657190439869191469f1be17a09173f717a304189c186c349c17493a226705fedd50cbf2050427968468c15cd5249c14ea72c17f4bf30a1051b089db590a8070d2420c4a0c34a0420d2810802cfd290e9064c490b3c58a54c3430c74c2273608d7829148f350276a3a38dcc929f108117f87683d1c2252a9f8f01c79ef05103e2747a7b50e9db9c2709f43e91e43ec907f176171a52fd3b0190203c1311b5c4e8e0c3829faed209168c0d524570a4c2dc3830ab523608ed4ad3e9713a32abf44a8930b70e0c2ad48d823b52b4fafca913bf859f833d9105a129f8f13b2f10092e57d6167e0cf6c8b6954ecaa8dc4efc5d51612641849e3ce343e0841248410628230a182611c07fc2045142446ae91e24c2c4344c2a97412616995a828e5546431504885acabd77a56a0a3851218b1986e5f0204d229edfc1a74930b70e0c2ad48d823b52b0d27c8c26bc1a32aa3713b587959228c30b49870584e18de2c1c1c305802d66054676bd5e0a3432a952ac4a9f8022937c3d001db9f18a930b5957aef4ad414722a922b923828530bca4b0c8a0c2c2ccce40cc23a619f93d1c62262162342c30c324881c303d8b1aa3e9f0b0440bd54d2277f06d88dd302190b07750c14d1012864457a1035142f51e206844d643061e303156055217d3874781c1c6a51e430535ca1850fb0e184182468aa42c403320e63abd77a56a0a39151c646a88944f32441861811410b244d4912bada4443c48557430a6d0caa8c8320c23a6118c348a13bf17471d2c247ac2f1448bab162bb22914cacb8d0c3eb0ac3f05da410e61a464542f9a6bd29f27c5e9dd43d5861a45870c3a625878748861a33f1f03649da390ba9ba9b291c2458612a40fe1dc5dd5ca149073a441102410c960c8d18114102f67c91d71f252143481fd1a448cc522c740958704176ae6f1002236558544822048219222e645648c05ecf923ae3e4a4286903fa34890e20f2fe15307182ca744112438a30e2023a67b0d9637f061a6a72a69f6eb0d2cb245535d08282ff30d8bab09fc021cb638216552b559859aa6191819d68082201e00823051208c306848808919159e1645d6f923ae3e4a4241cbd54d43883ca2767f09a0387c8861a26bedf2828240430829d3087ed8bab0f0b29d10430d1c48a89043780ca8b20917247490c2c37d2453be7db093a2af5c8390107170208814a827ebf15474517616e082c120a2b4d10ae5f1da41988d28a35233d07a38d8a8eb5aa8910b48a35d0ed31083e442c91461850f1f6d1ca310e61a46451aa18500949201aff0c1870c1a15fa1c408cefa25878769868e2895f0718d0201a0c7087e2e1241fc99a266648648021a43e91a2849128d132c20a2c20421dc0cd13342c3430a18234660ad672160ba7860a06decb1a19c41e420c2c4434e89bf000550b92d0a467c9e10616221a744d21f48d1424894689961051610210ec320e05d69d69a08a38a15a4486a4fb240ef4d094fd74c30f28bd487c8a2f7204430d2322d746d352b2fd3e4f050a8228228218262b460c1e306464647fc
end
end
end

end
