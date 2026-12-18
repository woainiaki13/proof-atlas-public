import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Conjectures.Erdos.P811V2.M01
set_option maxHeartbeats 40000000 in
section
set_option maxRecDepth 50000 in
section
section
namespace iF
def bits (ns: List Nat): Nat:= ns.foldr (fun i a=> 2^i ||| a) 0
lemma Mw (ns: List Nat) (i: Nat): (bits ns).testBit i= true↔ i ∈ ns:= by
  induction ns with
  | nil=> simp [bits]
  | cons a ns ih =>
    change (2^a ||| bits ns).testBit i= true↔ i ∈ a :: ns
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr_left eq_comm
def Xn (q: Nat): Nat :=
  (2 ^ (coord q 0)) ||| (2 ^ (6+ coord q 1)) ||| (2 ^ (12+ coord q 2)) |||
  (if coord q 0= coord q 1 then 0 else 2 ^ (18+ edge (coord q 0) (coord q 1))) |||
  (if coord q 0= coord q 2 then 0 else 2 ^ (33+ edge (coord q 0) (coord q 2))) |||
  (if coord q 1= coord q 2 then 0 else 2 ^ (48+ edge (coord q 1) (coord q 2))) |||
  (if rV (coord q 0) (coord q 2) then 2^63 else 2^64)
def ayQ (m u v: Nat): Nat :=
  262143 ||| (m <<< 18) ||| (u <<< 33) ||| (v <<< 48) ||| (3 <<< 63)
def F6 (ps: List Nat): Nat:= ps.foldr (fun q z=> Xn q ||| z) 0
lemma aCD {ps: List Nat} {q i: Nat} (hq: q ∈ ps)
    (he: (Xn q).testBit i= true): (F6 ps).testBit i= true:= by
  induction ps with
  | nil=> exact False.elim (List.not_mem_nil hq)
  | cons a xs ih =>
    change (Xn a ||| F6 xs).testBit i= true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hq with rfl | h
    · exact Or.inl he
    · exact Or.inr (ih h)
def Bp (q: Nat): Nat :=
  if coord q 1= coord q 2 then 15 else edge (coord q 1) (coord q 2)
def MQ (m u: Nat): List Nat :=
  (base m).filter fun q=> linked u (coord q 0) (coord q 2)
def groups (m u: Nat): Array Nat :=
  ((List.range 16).map fun k=> F6 ((MQ m u).filter fun q=> Bp q == k)).toArray
def active (m u: Nat): Nat :=
  bits ((List.range 15).filter fun k=> (MQ m u).any (fun q=> Bp q == k))
def aggregate (gs: Array Nat) (v: Nat): Nat :=
  (List.range 16).foldr
    (fun i n=> if i= 15∨ v.testBit i= true then gs[i]?.getD 0 ||| n else n) 0
def a8B: Array Nat := #[1,2,3,4,5,8,9,10,11,15,16,17,22,23,29]
def a7X (e: Nat): Nat :=
  let n:= a8B[e]?.getD 1
  2^(n/6) ||| 2^(Nat.mod n 6)
def clashes (m i j: Nat): Bool :=
  let v:= a7X i
  let w:= a7X j
  v &&& w == 0 &&
    (List.range 15).any (fun k=> m.testBit k && ((a7X k) &&& (v ||| w)) == 0)
def compatible (m i: Nat): Nat :=
  bits ((List.range 15).filter fun j => !(clashes m i j))
def nS (m u: Nat): Nat :=
  (List.range 15).foldl (fun z i=> if u.testBit i then z &&& compatible m i else z) (active m u)
def Bl (w: Nat): Nat→ List Nat
  | 0=> [0]
  | k+1 =>
    let prev:= Bl w k
    if w.testBit k then prev ++ prev.map (fun n=> n ||| 2^k) else prev
lemma a5v (w k v: Nat) (hv: v< 2^k)
    (hs : ∀ i,v.testBit i= true→ w.testBit i= true) :
    v ∈ Bl w k:= by
  induction k generalizing v with
  | zero =>
    have h: v= 0:= by simpa using hv
    simp [Bl,h]
  | succ k ih =>
    let n:= Nat.mod v (2^k)
    have hn: n< 2^k:= Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsub : ∀ i,n.testBit i= true→ w.testBit i= true:= by
      intro i h
      change (Nat.mod v (2^k)).testBit i= true at h
      have hh:= Nat.testBit_mod_two_pow v k i
      change (Nat.mod v (2 ^ k)).testBit i= _ at hh
      rw [hh] at h
      exact hs i (Bool.and_eq_true_iff.mp h).2
    have hm:= ih n hn hsub
    have he: (n ||| if v.testBit k then 2^k else 0)= v:= by
      apply Nat.eq_of_testBit_eq
      intro i
      change ((Nat.mod v (2^k)) ||| if v.testBit k then 2^k else 0).testBit i= _
      have hh:= Nat.testBit_mod_two_pow v k i
      change (Nat.mod v (2 ^ k)).testBit i= _ at hh
      rw [Nat.testBit_or,hh]
      by_cases hi: i< k
      · have hne: k ≠ i:= by omega
        cases v.testBit k <;> simp [hi,hne]
      · by_cases h: i= k
        · subst i
          cases v.testBit k <;> simp
        · have hh: k+1≤ i:= by omega
          have hq: v.testBit i= false:= Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hh))
          have hne: k ≠ i:= Ne.symm h
          cases v.testBit k <;> simp [hi,hne,hq]
    by_cases hb: v.testBit k= true
    · have hw:= hs k hb
      have hvp: v ∈ Bl w k ++ (Bl w k).map (fun r=> r ||| 2^k) :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨n,hm,by simpa [hb] using he⟩))
      simpa [Bl,hw] using hvp
    · have ef: v.testBit k= false:= Bool.eq_false_iff.mpr hb
      have nv: n= v:= by simpa [ef] using he
      have zz: v ∈ Bl w k:= nv ▸ hm
      by_cases hw: w.testBit k= true
      · simp [Bl,hw,zz]
      · have hh: w.testBit k= false:= Bool.eq_false_iff.mpr hw
        simpa [Bl,hh] using zz
def rS (p i: Nat): Nat:= Nat.mod (p / 6^i) 6
def q7 (m p: Nat): Nat :=
  (List.range 15).foldl (fun s i =>
    if m.testBit i then
      let e:= a8B[i]?.getD 1
      s ||| 2^(edge (rS p (e/6)) (rS p (Nat.mod e 6)))
    else s) 0
def Yh (x: Nat × Nat) (p: Nat) (swap: Bool): Nat × Nat :=
  let a:= q7 x.1 p
  let b:= q7 x.2 p
  if swap then (b,a) else (a,b)
def BU (oQ m u v: Nat) (gs: Array Nat): Bool :=
  oQ.testBit v && (aggregate gs v &&& ayQ m u v) == ayQ m u v
def oQ: Nat:= 0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000050000000000000005000101170001011f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f000000330000007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f0000000000000000000003030000070f00000000000000000000000000000005000000000000000500000000000000050000000000000005000000550000007f000005050000070f0111177f0111177f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f000000330000007f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000010000000f000000000000000000000000000000000000000000000000000300030007000f000000000000000000000000000000050000000000000005000000550000007f00000000000000050000000000000005000500050007000f0117117f0117117f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000011000000000001011700000011000101370000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000330000000000000303000000000000133300000000000000000000000000000011000000000000000000000011000000110000000000000055000000110000007f000011110105177f000013330105177f00000000000000000000000000000000000000000000000100000000000000330000000000000000000000000000000000000000000300030000000000130033000000000000000000000000000000110000000000000055000000110000007f00000000000000000000001100000011001100110117057f001300330117057f000000000000000000000000000101170000000000000505000011110103177f0000000000050005001100110117037f000101170107077f0113137f031717ff000000000000000500000011000101570000000000001555000015550103177f0000000000150055001500550117037f0115157f051717ff111717ff171717ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f0000000000000000000003030000070f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000010000000f000000000000000000000000000000000000000000000000000300030007000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000050000000000000005000005050000070f0000000000000005000500050007000f00000000000000050117171f0117171f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000033000000000000030300000000000013330000000000000000000000000000000000000000000000000000000000000101000000000000000000000000000101170000000000000101000001010001031700000000000000000000000000000000000000000000010100000101000001010000000000000505000011110015177f000001010000070f000013330015177f00000000000000000000000000000001000000000000000000000000000003030000000000000000000000000003000300000000000000000000000001030303000000000000000000000000000000550000000000010117000011110013177f0000000000050005000101170017077f010101010117073f0113173f01371f7f000000000000000000000000000005050000000000000101000001010000070f0000000000000000010101010117075f0000010100000101010303030117075f000000000000000500000000000015550000010100010517000015550013177f00000000010505050115175f01571f7f010505050117073f11171f7f11771f7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000033000000000000000000000000000000000000000000030003000000000013003300000000000000000000000000000001000000000000000000000000000003030000000000000000000000000003000300000000000000000000000001030303000000000000000000000000000000550000000000000505000101170007177f0000000000010117001100110017137f010101010107173f0117133f011f377f00000000000000000000000000000000000000000000000000000000000101170000000000000000000000000001000100000000000100010001000100030117000000000000000000000000000000000000000000050005001100110017157f00000000000100010001000100010001000100010007000f001300330017157f000000000000000000000000000500050000000000000000010101010107175f0000000000010001000100010007000f0001000100010001010303030107175f0000000000000005000000000015005500000000010505050117155f011f577f0001000100050117001500550017137f010505050107173f111f177f111f777f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000001100000000000011110000001100001333000000000011001100000011001300330000000001171737000000110117173700000000000000000000000000001111000000000000010100000101000013330000000001010101000000000117137700000101010303030000010101171377000000000000000000000011000015550000010100001555000111170007177f0000000001151777011111110157377f011111110517377f0117133f055f377f00000000000000000000000000110011000000000101010100000000011317770000000000010001000100010013003300010001010303030001000101131777000000000000000000000011001500550000000001171577011111110137577f0001000100150055001101170017077f011111110537177f0113173f05375f7f000000000000000000000000011717570000010101050505011111110317577f0001000101050505011111110357177f010101170107077f0113137f035757ff0000000000000005000000110117175700000101011715770117155f033f577f00010001011517770115175f03573f7f0115157f053737ff111f1fff177f7fff
structure d9 where
  u: Nat
  answers: List Nat
def a6c (a: Nat): Nat:= Nat.mod a 32768
def aP1 (a: Nat): Nat:= a / 32768
def aaL (a: Nat): Bool:= (aP1 a).testBit 0
def e7U (n a: Nat): Nat:= Nat.mod (aP1 a / 2) n
def Qt (n a: Nat): Nat:= (aP1 a / 2) / n
def Yo (twists: List Nat) (pairs: Array (Nat × Nat)) (u a: Nat): Bool :=
  match twists[e7U twists.length a]? with
  | none=> false
  | some p =>
    match pairs[Qt twists.length a]? with
    | none=> false
    | some q=> Yh (u,a6c a) p (aaL a) == q
def jc (m: Nat) (twists: List Nat) (pairs: Array (Nat × Nat))
    (r: d9): Bool :=
  let gs:= groups m r.u
  (Bl (nS m r.u) 15).all (fun v =>
    !(BU oQ m r.u v gs) || r.answers.any (fun a=> a6c a == v)) &&
  r.answers.all (Yo twists pairs r.u)
lemma ayp {m: Nat} {twists: List Nat} {pairs: Array (Nat × Nat)}
    {r: d9} (h: jc m twists pairs r= true)
    {v: Nat} (hv: v< 32768) (hsub : ∀ i,v.testBit i= true→ (nS m r.u).testBit i= true)
    (hel: BU oQ m r.u v (groups m r.u)= true) :
    ∃ a,a6c a= v∧ Yo twists pairs r.u a= true:= by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hmem: v ∈ Bl (nS m r.u) 15:= a5v _ _ _ hv hsub
  have hy:= List.all_eq_true.mp h₁ v hmem
  simp only [hel,Bool.not_true,Bool.false_or] at hy
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hy
  exact ⟨a,beq_iff_eq.mp he,List.all_eq_true.mp h₂ a ha⟩
lemma aeC {twists: List Nat} {pairs: Array (Nat × Nat)} {u a: Nat}
    (h: Yo twists pairs u a= true) :
    ∃ p ∈ twists, ∃ x,pairs[Qt twists.length a]? = some x ∧
      Yh (u,a6c a) p (aaL a)= x:= by
  unfold Yo at h
  split at h
  · rename_i he
    exact False.elim (Bool.noConfusion h)
  · rename_i p hp
    split at h
    · exact False.elim (Bool.noConfusion h)
    · rename_i x hx
      have hp' := List.mem_iff_getElem?.mpr ⟨_,hp⟩
      exact ⟨p,hp',x,hx,beq_iff_eq.mp h⟩
end iF
end
section
namespace cP
open bY dD
structure Shape (d: Data) (S: Finset (Words 3)): Prop where
  cells : ∀ q ∈ S, ∃ i: Fin d.pts.length,triple d i= q
  edges : ∀ (a b: Fin 3),a< b → ∀ e: Fin 15,JO d a b e= true →
    ∃ q ∈ S,sP (q a).val (q b).val= e.val
lemma bwn {d: Data} {S: Finset (Words 3)} (complete: Complete d)
    (cell : ∀ q ∈ S,grid d (q 0) (q 1) (q 2)= true)
    (edge : ∀ (a b: Fin 3),a< b → ∀ e: Fin 15,JO d a b e= true →
      picked e ∈ Dk S a b): Shape d S:= by
  classical
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i,h0,h1,h2⟩ := complete _ _ _ (cell q hq)
    refine ⟨i,funext ?_⟩
    intro j
    have dTC : ∀ j: Fin 3,j= 0∨ j= 1∨ j= 2:= by decide
    rcases dTC j with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · intro a b hab e he
    have hp:= edge a b hab e he
    simp only [Dk,Finset.mem_filter,Finset.mem_univ,true_and] at hp
    have indices_ok : ∀ e: Fin 15,
        sP (picked e).1.val (picked e).2.val= e.val ∧
        sP (picked e).2.val (picked e).1.val= e.val:= by decide
    rcases hp.2 with ⟨q,hq,ha,hb⟩ | ⟨q,hq,ha,hb⟩
    · exact ⟨q,hq,by rw [ha,hb]; exact (indices_ok e).1⟩
    · exact ⟨q,hq,by rw [ha,hb]; exact (indices_ok e).2⟩
def encoded (d: Data) (T: Finset (Words 4)): Cells:= fun i l =>
  if hi: i< d.pts.length then
    if hl: l< 6 then decide (Fin.snoc (triple d ⟨i,hi⟩) ⟨l,hl⟩ ∈ T) else false
  else false
lemma zV (d: Data) (T: Finset (Words 4)) (i: Fin d.pts.length) (l: Col) :
    encoded d T i l= true↔ Fin.snoc (triple d i) l ∈ T:= by
  simp [encoded,i.isLt,l.isLt]
lemma awE {d: Data} {T: Finset (Words 4)} (a: Fin 3) (e: Fin 15)
    (h: a8p d (encoded d T) a e= true) :
    ∃ w ∈ T,sP (w a.castSucc).val (w (Fin.last 3)).val= e.val:= by
  simp only [a8p,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨i,hi,l,hl,hedge,hcell⟩ := h
  have hi' : i< d.pts.length:= List.mem_range.mp hi
  have hl' : l< 6:= List.mem_range.mp hl
  let p: Fin d.pts.length:= ⟨i,hi'⟩
  let k: Col:= ⟨l,hl'⟩
  refine ⟨Fin.snoc (triple d p) k,(zV d T p k).mp hcell, ?_⟩
  rw [Fin.snoc_castSucc,Fin.snoc_last]
  exact hedge
lemma ckg {T: Finset (Words 4)} {w: Words 4} (hw: w ∈ T)
    (σ: Equiv.Perm (Fin 4)): Fin.init (w ∘ σ) ∈ face σ T:= by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(w ∘ σ) (Fin.last 3), ?_⟩
  rw [Fin.snoc_init_self]
  have e: (w ∘ σ) ∘ σ.symm= w:= by
    funext a
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rwa [e]
def aAu (a b: Fin 3): Equiv.Perm (Fin 4) :=
  if a= 0 then
    if b= 1 then Equiv.swap 2 3
    else (Equiv.swap 1 2).trans (Equiv.swap 1 3)
  else ((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)
lemma coords : ∀ (a b: Fin 3),a< b →
    aAu a b 0= a.castSucc∧ aAu a b 1= b.castSucc ∧
      aAu a b 2= Fin.last 3:= by decide
lemma abH {d: Data} {T: Finset (Words 4)} {S: Finset (Words 3)}
    (shape: Shape d S) (exts: iW T S) {w: Words 4} (hw: w ∈ T) :
    ∃ i: Fin d.pts.length,encoded d T i (w (Fin.last 3))= true ∧
      triple d i= Fin.init w:= by
  have front: Fin.init w ∈ S :=
    (exts _).mpr ⟨w (Fin.last 3),by rwa [Fin.snoc_init_self]⟩
  obtain ⟨i,htri⟩ := shape.cells _ front
  refine ⟨i,(zV _ _ _ _).mpr ?_,htri⟩
  rwa [htri,Fin.snoc_init_self]
lemma aKP {d: Data} {T: Finset (Words 4)} {S: Finset (Words 3)}
    (exts: iW T S) {i: Fin d.pts.length} (hi: triple d i ∈ S) :
    occupied (encoded d T) i= true:= by
  obtain ⟨c,hc⟩ := (exts _).mp hi
  exact List.any_eq_true.mpr ⟨c.val,List.mem_range.mpr c.isLt,(zV _ _ _ _).mpr hc⟩
lemma bzG {d: Data} {p: Profile 4} {S: Finset (Words 3)}
    (shape: Shape d S) (exts: iW (support p) S)
    (uniform : ∀ (a: Fin 4) (c: Col),mass p (fun q=> decide (q a= c))= 1/6) :
    ∀ l< 6, ∃ i ∈ indices d,encoded d (support p) i l= true:= by
  intro l hl
  let c: Col:= ⟨l,hl⟩
  have positive: 0< mass p (fun q=> decide (q (Fin.last 3)= c)):= by
    rw [uniform]
    norm_num
  obtain ⟨w,hw,hc⟩ := (Yb p _).mp positive
  obtain ⟨i,hi,_⟩ := abH shape exts hw
  rw [of_decide_eq_true hc] at hi
  exact ⟨i.val,List.mem_range.mpr i.isLt,hi⟩
lemma ckk {d: Data} {T: Finset (Words 4)} {S: Finset (Words 3)}
    (shape: Shape d S) (exts: iW T S) :
    ∀ a b e,a< b→ b< 3→ e< 15→ JO d a b e= true →
      ∃ i ∈ indices d,sP (color d i a) (color d i b)= e ∧
        occupied (encoded d T) i= true:= by
  intro a b e hab hb he hp
  obtain ⟨q,hq,hedge⟩ := shape.edges ⟨a,hab.trans hb⟩ ⟨b,hb⟩ hab ⟨e,he⟩ hp
  obtain ⟨i,rfl⟩ := shape.cells q hq
  exact ⟨i.val,List.mem_range.mpr i.isLt,hedge,aKP exts hq⟩
private lemma dDv : ∀ e: Fin 15,(picked e).1< (picked e).2:= by decide
private lemma dts : ∀ (e: Fin 15) (x y: Col),
    sP x.val y.val= e.val →
      (x= (picked e).1∧ y= (picked e).2) ∨
      (x= (picked e).2∧ y= (picked e).1):= by decide
private lemma aj4 {T: Finset (Words 3)} {w: Words 3} (hw: w ∈ T)
    (a b: Fin 3) (e: Fin 15) (h: sP (w a).val (w b).val= e.val) :
    picked e ∈ Dk T a b:= by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,dDv e, ?_⟩
  exact (dts e (w a) (w b) h).imp (fun h=> ⟨w,hw,h⟩) (fun h=> ⟨w,hw,h⟩)
private lemma cfB : ∀ (e f g: Fin 15),separated e f g= true →
    Disjoint (colors (picked f)) (colors (picked e)) ∧
      Disjoint (colors (picked f)) (colors (picked g)) ∧
      Disjoint (colors (picked e)) (colors (picked g)):= by decide
lemma b88 {d: Data} {T: Finset (Words 4)} {S: Finset (Words 3)}
    (shape: Shape d S) (exts: iW T S)
    (tri : ∀ σ: Equiv.Perm (Fin 4),sI (face σ T)) :
    ∀ a b e f,conflict d a b e f= true →
      ¬ (a8p d (encoded d T) a e= true∧ a8p d (encoded d T) b f= true):= by
  intro a b e f hc edges
  obtain ⟨ha,hb,he,hf⟩ := aC5 hc
  simp only [conflict,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨g,_,hsep,hg⟩ := hc.2.2
  let a' : Fin 3:= ⟨a,ha⟩
  let b' : Fin 3:= ⟨b,hb⟩
  let e' : Fin 15:= ⟨e,he⟩
  let f' : Fin 15:= ⟨f,hf⟩
  let σ:= aAu a' b'
  obtain ⟨z0,z1,z2⟩ := coords a' b' hc.2.1
  have h0: σ (Fin.castSucc (0: Fin 3))= a'.castSucc:= z0
  have h1: σ (Fin.castSucc (1: Fin 3))= b'.castSucc:= z1
  have h2: σ (Fin.castSucc (2: Fin 3))= Fin.last 3:= z2
  obtain ⟨wA,hwA,hedgeA⟩ := awE a' e' edges.1
  obtain ⟨wB,hwB,hedgeB⟩ := awE b' f' edges.2
  obtain ⟨q,hq,hedgeQ⟩ := shape.edges a' b' hc.2.1 g hg
  obtain ⟨c,hc'⟩ := (exts q).mp hq
  let wQ: Words 4:= Fin.snoc q c
  have edge0: picked e' ∈ Dk (face σ T) 2 0:= by
    apply aj4 (ckg hwA σ)
    have symEdge (x y: Nat): sP x y= sP y x:= by
      simp only [sP,min_comm x y,max_comm x y]
    change sP (wA (σ (Fin.castSucc (2: Fin 3)))).val
      (wA (σ (Fin.castSucc (0: Fin 3)))).val= e'.val
    rwa [h2,h0,symEdge]
  have edge1: picked f' ∈ Dk (face σ T) 1 2:= by
    apply aj4 (ckg hwB σ)
    change sP (wB (σ (Fin.castSucc (1: Fin 3)))).val
      (wB (σ (Fin.castSucc (2: Fin 3)))).val= f'.val
    rwa [h1,h2]
  have edge2: picked g ∈ Dk (face σ T) 0 1:= by
    apply aj4 (ckg hc' σ)
    change sP (wQ (σ (Fin.castSucc (0: Fin 3)))).val
      (wQ (σ (Fin.castSucc (1: Fin 3)))).val= g.val
    simpa only [h0,h1,wQ,Fin.snoc_castSucc] using hedgeQ
  exact tri σ _ edge1 _ edge0 ⟨picked g,edge2,cfB e' f' g hsep⟩
private lemma adU {k: ℕ} (p: Profile k) (a: Fin k) (A: Finset Col)
    (uniform : ∀ c: Col,mass p (fun q=> decide (q a= c))= 1/6) :
    (∑ q: Words k,if q a ∈ A then (p q: ℝ) else 0)= A.card* (1/6: ℝ):= by
  classical
  calc
    (∑ q: Words k,if q a ∈ A then (p q: ℝ) else 0) =
        ∑ q: Words k, ∑ c ∈ A,if q a= c then (p q: ℝ) else 0:= by
      exact Finset.sum_congr rfl fun q _ =>
        (Finset.sum_ite_eq A (q a) (fun _=> (p q: ℝ))).symm
    _ = ∑ c ∈ A, ∑ q: Words k,if q a= c then (p q: ℝ) else 0:= Finset.sum_comm
    _ = ∑ c ∈ A,(1/6: ℝ):= by
      refine Finset.sum_congr rfl fun c _ => ?_
      simpa only [mass,Finset.sum_filter,decide_eq_true_eq] using uniform c
    _= _:= by simp
private lemma cfl {j: ℕ} {p: Profile j} {A B: Finset Col} (eq: A.card= B.card)
    (a b: Fin j)
    (uniform : ∀ (a: Fin j) (c: Col),mass p (fun q=> decide (q a= c))= 1/6)
    {w: Words j} (hw: w ∈ support p) (hA: w a ∉ A) (hB: w b ∈ B) :
    ∃ z ∈ support p,z a ∈ A∧ z b ∉ B:= by
  classical
  by_contra! no
  have strict :
      (∑ z: Words j,if z a ∈ A then (p z: ℝ) else 0) <
        ∑ z: Words j,if z b ∈ B then (p z: ℝ) else 0:= by
    apply Finset.sum_lt_sum
    · intro z _
      by_cases hz: z a ∈ A
      · by_cases hB' : z b ∈ B
        · simp [hz,hB']
        · have npos : ¬ 0< (p z: ℝ) :=
            fun hp=> hB' (no z (mem_support.mpr hp) hz)
          simp [hz,hB',le_of_not_gt npos]
      · by_cases hB' : z b ∈ B
        · simpa [hz,hB'] using (p z).2.1
        · simp [hz,hB']
    · exact ⟨w,Finset.mem_univ _,by simpa [hA,hB] using mem_support.mp hw⟩
  rw [adU p a A (uniform a),adU p b B (uniform b),eq] at strict
  exact (lt_irrefl _ strict)
private def palette (mask: Nat): Finset Col :=
  Finset.univ.filter fun c=> cSE mask c.val
private lemma cxs (mask: Nat): (palette mask).card= (QG mask).length:= by
  have nd: (QG mask).Nodup:= List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd]
  apply Finset.card_bij (fun a _=> a.val)
  · intro a ha
    have h: cSE mask a.val= true:= (Finset.mem_filter.mp ha).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr a.isLt,h⟩)
  · intro a _ b _ eq
    exact Fin.ext eq
  · intro n hn
    have h:= List.mem_filter.mp (List.mem_toFinset.mp hn)
    exact ⟨⟨n,List.mem_range.mp h.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩,rfl⟩
lemma c3b {d: Data} {S: Finset (Words 3)} {p: Profile 4}
    (shape: Shape d S) (exts: iW (support p) S)
    (uniform : ∀ (a: Fin 4) (c: Col),mass p (fun q=> decide (q a= c))= 1/6) :
    ∀ a s t k l,a< 3→ k< 6→ l< 6→ (QG s).length= (QG t).length →
      cSE s k= false→ cSE t l= true→ ordered d (encoded d (support p)) a k l= true →
      ∃ k' ∈ QG s, ∃ l' ∈ bwY t,ordered d (encoded d (support p)) a k' l' = true:= by
  intro a s t k l ha hk hl eq hS hT hin
  simp only [ordered,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hin
  obtain ⟨i,hi,hik,hcell⟩ := hin
  let ii: Fin d.pts.length:= ⟨i,List.mem_range.mp hi⟩
  let ll: Col:= ⟨l,hl⟩
  let a' : Fin 3:= ⟨a,ha⟩
  let w: Words 4:= Fin.snoc (triple d ii) ll
  have hw: w ∈ support p:= (zV d (support p) ii ll).mp hcell
  have hAw: w a'.castSucc ∉ palette s:= by
    have hval: (w a'.castSucc).val= k:= by
      simpa only [w,Fin.snoc_castSucc,triple,ii,a'] using hik
    simp [palette,hval,hS]
  have hBw: w (Fin.last 3) ∈ palette t:= by
    rw [show w (Fin.last 3)= ll from Fin.snoc_last _ _]
    simp [palette,ll,hT]
  have heq: (palette s).card= (palette t).card:= by rwa [cxs,cxs]
  obtain ⟨z,hz,hzA,hzB⟩ := cfl heq _ _ uniform hw hAw hBw
  let colA:= z a'.castSucc
  let colB:= z (Fin.last 3)
  have hcolA: colA.val ∈ QG s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr colA.isLt,(Finset.mem_filter.mp hzA).2⟩
  have hcolB: colB.val ∈ bwY t:= by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr colB.isLt, ?_⟩
    have hFalse: cSE t colB.val ≠ true :=
      fun hp=> hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    simp [Bool.eq_false_iff.mpr hFalse]
  obtain ⟨j,hj,htri⟩ := abH shape exts hz
  refine ⟨colA.val,hcolA,colB.val,hcolB,List.any_eq_true.mpr ?_⟩
  refine ⟨j.val,List.mem_range.mpr j.isLt,Bool.and_eq_true_iff.mpr ⟨?_,hj⟩⟩
  apply beq_iff_eq.mpr
  have hz' := congrArg (fun q: Words 3=> (q a').val) htri
  exact hz'
lemma ayA {d: Data} {T: Finset (Words 4)} {S: Finset (Words 3)} {p: Profile 4}
    (shape: Shape d S) (exts: iW T S) (hp: support p= T)
    (uniform : ∀ (a: Fin 4) (c: Col),mass p (fun q=> decide (q a= c))= 1/6)
    (tri : ∀ σ: Equiv.Perm (Fin 4),sI (face σ T)) :
    cge d (encoded d T):= by
  subst T
  exact ⟨bzG shape exts uniform,ckk shape exts,
    b88 shape exts tri,c3b shape exts uniform⟩
lemma cIQ {d: Data} {S: Finset (Words 3)} (shape: Shape d S)
    {a b: Fin 3} {e: Fin 15} {ts: List Trace} (cut: Cut.ok d a b e ts= true)
    (hab: a< b) (he: JO d a b e= true)
    (extend : ∀ q ∈ S, ∀ i: Col, ∃ T: Finset (Words 4),iW T S ∧
      Fin.snoc q i ∈ T ∧ ∃ p: Profile 4,support p= T ∧
        (∀ (a: Fin 4) (c: Col),mass p (fun q=> decide (q a= c))= 1/6) ∧
        ∀ σ: Equiv.Perm (Fin 4),sI (face σ T)): False:= by
  let present (i: Nat): Bool :=
    if hi: i< d.pts.length then decide (triple d ⟨i,hi⟩ ∈ S) else false
  apply enD cut (present:= present)
  · obtain ⟨q,hq,hedge⟩ := shape.edges a b hab e he
    obtain ⟨i,rfl⟩ := shape.cells q hq
    exact ⟨i.val,List.mem_range.mpr i.isLt,hedge,by simp [present,i.isLt,hq]⟩
  · intro i l hi hl hRoot
    let ii: Fin d.pts.length:= ⟨i,hi⟩
    let ll: Col:= ⟨l,hl⟩
    have hMem: triple d ii ∈ S:= by simpa [present,hi] using hRoot
    obtain ⟨T,exts,hcell,p,hp,uniform,tri⟩ := extend _ hMem ll
    exact ⟨encoded d T,ayA shape exts hp uniform tri,(zV _ _ ii ll).mpr hcell⟩
end cP
end
section
open Filter MeasureTheory Finset
open bY eD dD
namespace d5
def kT (a b: Nat): Prop:= a &&& b= a
lemma l7 (a b: Nat) :
    kT a b ↔ ∀ i,a.testBit i= true→ b.testBit i= true:= by
  unfold kT
  constructor
  · intro h i hi
    have e:= congrArg (fun n: Nat=> n.testBit i) h
    simpa [Nat.testBit_and,hi] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi: a.testBit i
    · simp [Nat.testBit_and,hi]
    · simp [Nat.testBit_and,hi,h i hi]
lemma kT.trans {a b c: Nat} (h: kT a b) (g: kT b c) :
    kT a c:= by
  rw [l7] at h g ⊢
  exact fun i hi=> g i (h i hi)
def Downward (caps: Set Nat): Prop := ∀ a b,kT a b→ b ∈ caps→ a ∈ caps
lemma eub: Downward {m | abV m}:= by
  intro a b hab h
  change abV b at h
  change abV a
  rcases h with h | h | h | h
  · exact Or.inl (hab.trans h)
  · exact Or.inr (Or.inl (hab.trans h))
  · exact Or.inr (Or.inr (Or.inl (hab.trans h)))
  · exact Or.inr (Or.inr (Or.inr (hab.trans h)))
def m8 (seeds: List Nat): Set Nat :=
  {m | ∃ g: Fin 32768,kT m g.val ∧
    ∃ n ∈ seeds, ∃ f: Col→ Col,Renames g.val n f}
lemma r8 (seeds: List Nat): Downward (m8 seeds):= by
  intro a b hab hb
  obtain ⟨g,hbg,hn⟩ := hb
  exact ⟨g,hab.trans hbg,hn⟩
def kC: Set Nat:= m8 [662,684,920,1884,5905]
def Ck: Set Nat:= m8 [662,684,920,1880,632]
def jg: Set Nat:= m8 [662,684,920,1880]
def footprint {k: Nat} (q r: Words k): Nat :=
  dW (((List.finRange k).filter (fun a=> q a != r a)).map
    (fun a=> jB (q a) (r a)))
lemma bGV {k: Nat} (q r: Words k) (i: Nat) :
    (footprint q r).testBit i= true ↔
      ∃ a,q a ≠ r a∧ jB (q a) (r a)= i:= by
  simp only [footprint,Gk,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,bne_iff_ne]
abbrev Dist:= (k: Nat)→ ProbabilityMeasure (Profile k)
def cgg (μ: Dist) (m: Nat): Prop :=
  c7 μ 2 {p | e4 p= m} ≠ 0
def iE (μ: Dist) (caps: Set Nat): Prop :=
  ∀ᵐ p ∂(c7 μ 2),e4 p ∈ caps
def axj {K: Type*} (μ: Dist) (keyOf: Finset (Words 3)→ K→ Prop)
    (active: Set K): Prop :=
  ∀ᵐ p ∂(c7 μ 3), ∀ k,keyOf (support p) k→ k ∈ active
structure djM (K: Type*) where
  caps: Set Nat
  active: Set K
def Valid {K: Type*} (μ: Dist) (keyOf: Finset (Words 3)→ K→ Prop)
    (policy: djM K): Prop:= iE μ policy.caps∧ axj μ keyOf policy.active
def og {K: Type*} (μ: Dist) (keyOf: Finset (Words 3)→ K→ Prop)
    (policy: djM K) (p: Profile 4): Prop :=
  (∀ (a: Fin 4) (i: Col),mass p (fun q=> decide (q a= i))= 1/6) ∧
  (∀ q ∈ support p, ∀ r ∈ support p,
    ∃ m ∈ policy.caps,cgg μ m∧ kT (footprint q r) m) ∧
  (∀ σ: Equiv.Perm (Fin 4),sI (face σ (support p)) ∧
    ∀ k,keyOf (face σ (support p)) k→ k ∈ policy.active) ∧
  (∀ (σ: Equiv.Perm (Fin 4)) (τ: Equiv.Perm (Fin 3)),
    CJ (face τ (face σ (support p))) ∈ policy.caps)
lemma vV (p: Profile 2): e4 p< 32768:= by
  rw [← gC]
  exact eW.gJ _ _ _
private lemma c3a {k: ℕ} (q r: Words k) (p: Profile 2)
    (cells : ∀ a,0< (p ![q a,r a]: ℝ)): kT (footprint q r) (e4 p):= by
  rw [l7]
  intro i hi
  obtain ⟨a,hne,rfl⟩ := (bGV q r i).mp hi
  have adjacent' : adjacent (e4 p) (q a) (r a)= true:= by
    rw [← gC,eW.gP]
    exact ⟨hne,Or.inl ⟨![q a,r a],mem_support.mpr (cells a),rfl,rfl⟩⟩
  exact (Bool.and_eq_true_iff.mp adjacent').2
lemma bPS {ε: ℝ} {μ: Dist} (h: Laws ε μ) {caps: Set Nat}
    (pair: iE μ caps) (k: ℕ) : ∀ᵐ p ∂(c7 μ k),
    ∀ q ∈ support p, ∀ r ∈ support p,
      ∃ m ∈ caps,cgg μ m∧ kT (footprint q r) m:= by
  classical
  apply ae_all_iff.mpr
  intro q
  have each (r: Words k) : ∀ᵐ p ∂(c7 μ k),q ∈ support p→ r ∈ support p →
      ∃ m ∈ caps,cgg μ m∧ kT (footprint q r) m:= by
    by_cases existsMask : ∃ m ∈ caps,cgg μ m∧ kT (footprint q r) m
    · exact Filter.Eventually.of_forall fun _ _ _=> existsMask
    have vanishing : ∀ᵐ p ∂(c7 μ 2), ∏ a,(p ![q a,r a]: ℝ)= 0:= by
      filter_upwards [pair,mC (c7 μ 2) e4] with p hp hLive
      by_contra nozero
      have cells (a: Fin k): 0< (p ![q a,r a]: ℝ):= by
        refine lt_of_le_of_ne (p _).2.1 (fun hz=> nozero ?_)
        exact Finset.prod_eq_zero (Finset.mem_univ a) hz.symm
      exact existsMask ⟨e4 p,hp,hLive,c3a q r p cells⟩
    have integralProduct: (∫ p,(p q: ℝ)* (p r: ℝ) ∂(c7 μ k))= 0:= by
      rw [h.rectangles k q r]
      exact (integral_congr_ae vanishing).trans (by simp)
    have nonneg (p: Profile k): 0≤ (p q: ℝ)* (p r: ℝ) :=
      mul_nonneg (p q).2.1 (p r).2.1
    have integrable: Integrable (fun p: Profile k=> (p q: ℝ)* (p r: ℝ))
        (c7 μ k):= by
      have measurable: Measurable (fun p: Profile k=> (p q: ℝ)* (p r: ℝ)):= by fun_prop
      apply (integrable_const (1: ℝ)).mono' measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun p=> by
        rw [Real.norm_eq_abs,abs_of_nonneg (nonneg p)]
        exact mul_le_one₀ (p q).2.2 (p r).2.1 (p r).2.2
    have vanish : ∀ᵐ p ∂(c7 μ k),(p q: ℝ)* (p r: ℝ)= 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall nonneg) integrable).mp
        integralProduct
    filter_upwards [vanish] with p hp hq hr
    exact False.elim ((ne_of_gt (mul_pos (mem_support.mp hq) (mem_support.mp hr))) hp)
  filter_upwards [ae_all_iff.mpr each] with p hp hq r hr
  exact hp r hq hr
lemma ayz {K: Type*} {ε: ℝ} {μ: Dist}
    {keyOf: Finset (Words 3)→ K→ Prop} {policy: djM K}
    (laws: Laws ε μ) (valid: Valid μ keyOf policy) :
    ∀ᵐ p ∂(c7 μ 4),og μ keyOf policy p:= by
  have root:= zC (laws.marginal 3) (laws.permute 4)
    (Rule:= fun S => ∀ key,keyOf S key→ key ∈ policy.active) valid.2
  have pair:= zC (laws.marginal 2) (laws.permute 3)
    (Rule:= fun S=> CJ S ∈ policy.caps) valid.1
  have pairOfFour:= zC (laws.marginal 3) (laws.permute 4)
    (Rule:= fun S => ∀ τ,CJ (face τ S) ∈ policy.caps) pair
  filter_upwards [laws.uniform 4,bPS laws valid.1 4,
    Kx laws,root,pairOfFour] with p hu hf ht hr hp
  exact ⟨hu,hf,fun σ=> ⟨ht σ,hr σ⟩,hp⟩
end d5
end
section
namespace iF
lemma c2W (q: Fin 216) (t: Fin 65) :
    (Xn q.val).testBit t.val= hit t.val q.val:= by
  decide +kernel +revert
lemma awB {m i: Nat} (hm: m< 32768)
    (hi: m.testBit i= true): i< 15:= by
  by_cases hn: i< 15
  · exact hn
  · exfalso
    have hle: 15≤ i:= by omega
    have hz: m.testBit i= false:= Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (show 0< (2: Nat) by decide) hle))
    rw [hi] at hz
    contradiction
private lemma cSH {m n t: Nat} (hm: m< 32768)
    (ht: (m <<< n).testBit t= true) :
    n≤ t∧ t< n+ 15∧ m.testBit (t - n)= true:= by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at ht
  have hle: n≤ t:= of_decide_eq_true ht.1
  have hlt:= awB hm ht.2
  exact ⟨hle,by omega,ht.2⟩
lemma cNj {m u v t: Nat} (hm: m< 32768) (hu: u< 32768)
    (hv: v< 32768) (h: (ayQ m u v).testBit t= true) :
    t< 65∧ required m u v t= true:= by
  simp only [ayQ,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h
  · have ht: t< 18:= by
      by_cases ht: t< 18
      · exact ht
      · exfalso
        have hh: 18≤ t:= by omega
        have hz: (262143: Nat).testBit t= false:= Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show 262143< 2^18 by decide)
            (Nat.pow_le_pow_right (show 0< (2: Nat) by decide) hh))
        rw [h] at hz
        contradiction
    exact ⟨by omega,by simp [required,ht]⟩
  · obtain ⟨a,b,c⟩ := cSH hm h
    exact ⟨by omega,by simpa [required,show ¬t< 18 by omega,show t< 33 by omega] using c⟩
  · obtain ⟨a,b,c⟩ := cSH hu h
    exact ⟨by omega,by simpa [required,show ¬t< 18 by omega,show ¬t< 33 by omega,show t< 48 by omega] using c⟩
  · obtain ⟨a,b,c⟩ := cSH hv h
    exact ⟨by omega,by simpa [required,show ¬t< 18 by omega,show ¬t< 33 by omega,show ¬t< 48 by omega,show t< 63 by omega] using c⟩
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    have hle: 63≤ t:= of_decide_eq_true h.1
    have h₀:= h
    have hlt: t< 65:= by
      by_cases h: t< 65
      · exact h
      · exfalso
        have hh: 2≤ t - 63:= by omega
        have hz: (3: Nat).testBit (t - 63)= false:= Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show 3< 2^2 by decide) (Nat.pow_le_pow_right (show 0< (2: Nat) by decide) hh))
        have ht:= h₀.2
        rw [ht] at hz
        contradiction
    have h63: t= 63∨ t= 64:= by omega
    exact ⟨hlt,h63.elim (fun h=> h ▸ rfl) (fun h=> h ▸ rfl)⟩
lemma dw7 (q: Fin 216): Bp q.val< 16:= by decide +kernel +revert
private lemma ad1 {m u v q: Nat} (hq: q ∈ pts m u v) :
    q ∈ MQ m u∧ q< 216 ∧
      (Bp q= 15∨ v.testBit (Bp q)= true):= by
  obtain ⟨hb,ha⟩ := List.mem_filter.mp hq
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ha
  have hqg: q ∈ MQ m u:= List.mem_filter.mpr ⟨hb,h0⟩
  have hb' : q< 216:= List.mem_range.mp (List.mem_filter.mp hb).1
  refine ⟨hqg,hb',?_⟩
  by_cases h: coord q 1= coord q 2
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (by simpa [Bp,linked,h] using h1)
private lemma cJi (m u k: Nat) (hk: k< 16) :
    (groups m u)[k]?.getD 0 =
      F6 ((MQ m u).filter fun q=> Bp q == k):= by
  unfold groups
  simp [hk]
private lemma ayx {gs: Array Nat} {is: List Nat} {i v t: Nat}
    (hi: i ∈ is) (hsel: i= 15∨ v.testBit i= true)
    (hbit: (gs[i]?.getD 0).testBit t= true) :
    (is.foldr (fun k n=> if k= 15∨ v.testBit k= true then gs[k]?.getD 0 ||| n else n) 0).testBit t= true:= by
  induction is with
  | nil=> exact False.elim (List.not_mem_nil hi)
  | cons j is ih =>
    rcases List.mem_cons.mp hi with rfl | hh
    · simp [List.foldr,hsel,Nat.testBit_or,hbit]
    · have hr:= ih hh
      by_cases hs: j= 15∨ v.testBit j= true
      · simp [List.foldr,hs,Nat.testBit_or,hr]
      · simpa [List.foldr,hs] using hr
lemma a8w {m u v q t: Nat} (hq: q ∈ pts m u v) (ht: t< 65)
    (hh: hit t q= true): (aggregate (groups m u) v).testBit t= true:= by
  obtain ⟨hg,hq0,hsel⟩ := ad1 hq
  have hk: Bp q< 16:= dw7 ⟨q,hq0⟩
  apply ayx (List.mem_range.mpr hk) hsel
  rw [cJi _ _ _ hk]
  apply aCD (q:= q)
  · exact List.mem_filter.mpr ⟨hg,beq_self_eq_true _⟩
  · exact (c2W ⟨q,hq0⟩ ⟨t,ht⟩).trans hh
private lemma a13 {m u j w: Nat} {is: List Nat}
    (h: w.testBit j= true)
    (hc : ∀ i ∈ is,u.testBit i= true→ (compatible m i).testBit j= true) :
    (is.foldl (fun z i=> if u.testBit i then z &&& compatible m i else z) w).testBit j= true:= by
  induction is generalizing w with
  | nil=> exact h
  | cons i is ih =>
    apply ih
    · cases he: u.testBit i
      · simpa [he] using h
      · have hz:= hc i (List.mem_cons_self) he
        simp [he,Nat.testBit_and,h,hz]
    · exact fun k hk=> hc k (List.mem_cons_of_mem _ hk)
lemma Xk {m u v: Nat} (hm: m< 32768) (hu: u< 32768)
    (hv: v< 32768) (hcap: oQ.testBit v= true)
    (hreq : ∀ t,required m u v t= true → ∃ q ∈ pts m u v,hit t q= true)
    (hclash : ∀ i j,i< 15→ j< 15→ u.testBit i= true→ v.testBit j= true →
      clashes m i j= false) :
    (∀ j,v.testBit j= true→ (nS m u).testBit j= true) ∧
    BU oQ m u v (groups m u)= true:= by
  constructor
  · intro j hj
    have hb:= awB hv hj
    have hr: required m u v (48+j)= true:= by
      simpa [required,show ¬48+j< 18 by omega,show ¬48+j< 33 by omega,
        show ¬48+j< 48 by omega,show 48+j< 63 by omega] using hj
    obtain ⟨q,hq,hqj⟩ := hreq _ hr
    simp only [hit,show ¬48+j< 18 by omega,show ¬48+j< 33 by omega,show ¬48+j< 48 by omega,show 48+j< 63 by omega,ite_false,ite_true,Nat.add_sub_cancel_left] at hqj
    obtain ⟨hn,hE⟩ := Bool.and_eq_true_iff.mp hqj
    have hne: coord q 1 ≠ coord q 2:= by simpa using hn
    have hKind: Bp q= j:= by simpa [Bp,hne] using hE
    have hact: (active m u).testBit j= true:= by
      apply (Mw _ _).mpr
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,
        List.any_eq_true.mpr ⟨q,(ad1 hq).1,beq_iff_eq.mpr hKind⟩⟩
    apply a13 hact
    intro i hi hiu
    apply (Mw _ _).mpr
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,by simp [hclash i j (List.mem_range.mp hi) hb hiu hj]⟩
  · simp only [BU,hcap,Bool.true_and,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    cases hbit: (ayQ m u v).testBit t
    · simp
    · have ht:= cNj hm hu hv hbit
      obtain ⟨q,hq,hh⟩ := hreq t ht.2
      simp [a8w hq ht.1 hh]
end iF
end
section
open dD
namespace dM
abbrev C:= Fin 6
namespace Num
def edge (b: Fin 15): C × C :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)][b.val]?.getD (0,0)
def ayy: Array Nat := #[
  0,0,0,0,0,0,0,0,0,16384,8192,4096,2048,1024,512,0,0,0,0,0,0,16384,8192,4096,0,0,0,256,128,64,0,0,0,0,0,16384,0,2048,1024,0,256,128,0,0,32,0,0,0,0,0,8192,2048,0,512,256,0,64,0,32,0,0,0,0,0,0,4096,1024,512,0,128,64,0,32,0,0,0,0,16384,8192,4096,0,0,0,0,0,0,0,16,8,4,0,16384,0,2048,1024,0,0,0,0,0,16,8,0,0,2,0,8192,2048,0,512,0,0,0,0,16,0,4,0,2,0,0,4096,1024,512,0,0,0,0,0,8,4,0,2,0,0,16384,0,0,256,128,0,0,16,8,0,0,0,0,0,1,8192,0,256,0,64,0,16,0,4,0,0,0,0,1,0,4096,0,128,64,0,0,8,4,0,0,0,0,1,0,0,2048,256,0,0,32,16,0,0,2,0,0,1,0,0,0,1024,128,0,32,0,8,0,2,0,0,1,0,0,0,0,512,64,32,0,0,4,2,0,0,1,0,0,0,0,0
]
def forbid (i j: Fin 15): Nat:= ayy[(15*i.val+j.val)]?.getD 0
def bw4 (m: Nat) (i: Fin 15): List (Fin 15)→ Nat
  | []=> 0
  | j::t=> if m &&& forbid i j= 0 then (1 <<< j.val) ||| bw4 m i t else bw4 m i t
def je (m: Nat) (i: Fin 15): Nat:= bw4 m i (List.finRange 15)
def permits (m: Nat) (i j: C): Bool:= i == j || adjacent m i j
def zH (root m: Nat): List (Fin 15)→ Nat
  | []=> 32767
  | i :: is=> if m.testBit i.val then je root i &&& zH root m is else zH root m is
def kH (root m: Nat): Nat:= zH root m (List.finRange 15)
def options (root: Nat): List (Fin 15)→ List Nat
  | []=> [32767]
  | i :: is =>
      let l:= options root is
      let c:= je root i
      (l ++ l.map (fun m=> c &&& m)).eraseDups
def lB (m u v: Nat): Bool :=
  (List.finRange 15).all fun i =>
    let a:= (edge i).1
    let b:= (edge i).2
    !adjacent m a b ||
      (List.finRange 6).any (fun k =>
        (permits u a k && permits v b k) || (permits u b k && permits v a k))
end Num
end dM
end
section
open Filter MeasureTheory Finset
open bY eD eW dD d5
namespace jG
structure Head where
  old: Nat
  half: Finset Col
  same: Bool
structure Key where
  head: Head
  left: Nat
  right: Nat
instance: Countable Head:= Function.Injective.countable
    (f:= fun h: Head=> (h.old,h.half,h.same)) (by
  intro a b h
  cases a
  cases b
  simpa using h)
instance: Countable Key:= Function.Injective.countable
    (f:= fun k: Key=> (k.head,k.left,k.right)) (by
  intro a b h
  cases a
  cases b
  simpa using h)
def Diagonal {k: Nat} (S: Finset (Words k)) (a b: Fin k): Prop :=
  ∃ q ∈ S,q a= q b
def ajq {k: Nat} (S: Finset (Words k)) (J: Finset Col) (a b: Fin k) (same: Bool): Prop :=
  ∃ q ∈ S,jW J a b q= same
def keyOf (S: Finset (Words 3)) (key: Key): Prop :=
  b9 S 0 1= key.head.old ∧
  b9 S 0 2= key.left ∧
  b9 S 1 2= key.right ∧
  nW key.head.old key.head.half key.head.same ∧
  ¬Diagonal S 0 1 ∧
  ajq S key.head.half 0 2 true ∧
  ajq S key.head.half 0 2 false
abbrev CZ:= Head→ Option (List (Nat × Nat))
def Listed (L: CZ) (key: Key): Prop :=
  ∀ choices,L key.head= some choices →
    ∃ pair ∈ choices,kT key.left pair.1∧ kT key.right pair.2
def Covered (μ: Dist) (L: CZ): Prop:= axj μ keyOf {key | Listed L key}
def tracked (caps: Set Nat) (L: CZ): djM Key:= ⟨caps, {key | Listed L key}⟩
def O5 (T: Finset (Words 4)) (L: CZ): Prop :=
  ∀ (σ: Equiv.Perm (Fin 4)) (key: Key),keyOf (face σ T) key→ Listed L key
def Aligned (perm: Equiv.Perm Col) (src dst: Key): Prop :=
  Renames src.head.old dst.head.old perm ∧
  (dst.head.half= src.head.half.map perm.toEmbedding ∨
    dst.head.half= Finset.univ \ src.head.half.map perm.toEmbedding) ∧
  dst.head.same= src.head.same ∧
  ((Renames src.left dst.left perm∧ Renames src.right dst.right perm) ∨
    (Renames src.left dst.right perm∧ Renames src.right dst.left perm))
def aBS (seeds: List Key) (k: Key): Prop :=
  ∃ src ∈ seeds, ∃ perm: Equiv.Perm Col,Aligned perm src k
lemma dRZ {μ: Dist} {seeds: List Key} {L: CZ}
    (prior: axj μ keyOf {k | aBS seeds k})
    (lookupComplete : ∀ src ∈ seeds, ∀ perm: Equiv.Perm Col, ∀ k,Aligned perm src k →
      ∀ opts,L k.head= some opts→ (k.left,k.right) ∈ opts): Covered μ L:= by
  filter_upwards [prior] with p hp
  intro k hk opts hopt
  obtain ⟨src,hs,perm,hp⟩ := hp k hk
  have hmem:= lookupComplete src hs perm k hp opts hopt
  exact ⟨(k.left,k.right),hmem,(l7 _ _).2 (fun _ h=> h),
    (l7 _ _).2 (fun _ h=> h)⟩
lemma enP {S: Finset (Words 3)} {key: Key} (h: keyOf S key) :
    ∀ q ∈ S,jW key.head.half 0 1 q= key.head.same:= by
  intro q hq
  have hn: q 0 ≠ q 1:= fun ht=> h.2.2.2.2.1 ⟨q,hq,ht⟩
  have hh: adjacent (b9 S 0 1) (q 0) (q 1)= true :=
    (gP S 0 1 _ _).2 ⟨hn,Or.inl ⟨q,hq,rfl,rfl⟩⟩
  rw [h.1] at hh
  exact h.2.2.2.1.2 _ _ hh
lemma ayv {T: Finset (Words 4)} (σ: Equiv.Perm (Fin 4)) (a b: Fin 3)
    (P: Col→ Col→ Prop) :
    (∃ q ∈ face σ T,P (q a) (q b)) ↔
      ∃ w ∈ T,P (w (σ a.castSucc)) (w (σ b.castSucc)):= by
  classical
  constructor
  · rintro ⟨q,hq,hp⟩
    obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp hq
    refine ⟨Fin.snoc q i ∘ σ.symm,hi,?_⟩
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,Fin.snoc_castSucc] using hp
  · rintro ⟨w,hw,hp⟩
    refine ⟨Fin.init (w ∘ σ),cP.ckg hw σ, ?_⟩
    exact hp
lemma dJG {T: Finset (Words 4)} (σ: Equiv.Perm (Fin 4)) (a b: Fin 3) :
    Diagonal (face σ T) a b↔ Diagonal T (σ a.castSucc) (σ b.castSucc) :=
  ayv σ a b (· = ·)
lemma dS5 {T: Finset (Words 4)} (σ: Equiv.Perm (Fin 4)) (J: Finset Col)
    (a b: Fin 3) (same: Bool) :
    ajq (face σ T) J a b same↔ ajq T J (σ a.castSucc) (σ b.castSucc) same :=
  ayv σ a b (fun i j=> (decide (i∈J) == decide (j∈J))= same)
lemma aTy {T: Finset (Words 4)} (σ: Equiv.Perm (Fin 4)) (a b: Fin 3)
    (i j: Col) :
    BZ (face σ T) a b i j↔ BZ T (σ a.castSucc) (σ b.castSucc) i j :=
  ayv σ a b (fun x y=> x=i∧ y=j)
lemma Xo {T: Finset (Words 4)} (σ: Equiv.Perm (Fin 4)) (a b: Fin 3) :
    b9 (face σ T) a b= b9 T (σ a.castSucc) (σ b.castSucc):= by
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  have hh: adjacent (b9 (face σ T) a b) i j= true ↔
      adjacent (b9 T (σ a.castSucc) (σ b.castSucc)) i j= true:= by
    simp only [gP,aTy]
  cases h₁: adjacent (b9 (face σ T) a b) i j <;>
    cases h₂: adjacent (b9 T (σ a.castSucc) (σ b.castSucc)) i j <;>
    simp_all
lemma aKX {μ: Dist} {L: CZ} {caps: Set Nat} {p: Profile 4}
    (h: og μ keyOf (tracked caps L) p): O5 (support p) L :=
  fun σ key hk=> (h.2.2.1 σ).2 key hk
lemma eBQ {ε: ℝ} {μ: Dist} (laws: Laws ε μ) {L: CZ}
    (prior: Covered μ L) :
    ∀ᵐ p ∂(c7 μ 4),O5 (support p) L :=
  zC (laws.marginal 3) (laws.permute 4)
    (Rule:= fun S => ∀ key,keyOf S key→ Listed L key) prior
lemma dPJ {T: Finset (Words 4)} {L: CZ} (prior: O5 T L)
    (σ: Equiv.Perm (Fin 4)) (head: Head) {options: List (Nat × Nat)}
    (lookup: L head= some options)
    (old: b9 T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc)= head.old)
    (half: nW head.old head.half head.same)
    (noDiagonal : ¬Diagonal T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc))
    (hitSame: ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) true)
    (hitOpposite: ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) false) :
    ∃ pair ∈ options,
      kT (b9 T (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc)) pair.1 ∧
      kT (b9 T (σ (1: Fin 3).castSucc) (σ (2: Fin 3).castSucc)) pair.2:= by
  let u:= b9 T (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc)
  let v:= b9 T (σ (1: Fin 3).castSucc) (σ (2: Fin 3).castSucc)
  have hkey: keyOf (face σ T) ⟨head,u,v⟩ := by
    refine ⟨(Xo σ 0 1).trans old,Xo σ 0 2,Xo σ 1 2,
      half,fun h=> noDiagonal ((dJG σ 0 1).1 h),
      (dS5 σ head.half 0 2 true).2 hitSame,(dS5 σ head.half 0 2 false).2 hitOpposite⟩
  exact prior σ ⟨head,u,v⟩ hkey options lookup
lemma bOO {T: Finset (Words 4)} {L: CZ} (prior: O5 T L)
    (σ: Equiv.Perm (Fin 4)) (head: Head) {options: List (Nat × Nat)}
    (lookup: L head= some options)
    (old: b9 T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc)= head.old)
    (half: nW head.old head.half head.same) :
    Diagonal T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc) ∨
      ¬ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) true ∨
      ¬ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) false ∨
      ∃ pair ∈ options,
        kT (b9 T (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc)) pair.1 ∧
        kT (b9 T (σ (1: Fin 3).castSucc) (σ (2: Fin 3).castSucc)) pair.2:= by
  classical
  by_cases hd: Diagonal T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc)
  · exact Or.inl hd
  right
  by_cases ht: ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) true
  · right
    by_cases hf: ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) false
    · exact Or.inr (dPJ prior σ head lookup old half hd ht hf)
    · exact Or.inl hf
  · exact Or.inl ht
lemma eu8 {T: Finset (Words 4)} {L: CZ} (prior: O5 T L)
    (σ: Equiv.Perm (Fin 4)) (head: Head)
    (lookup: L head= some [])
    (old: b9 T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc)= head.old)
    (half: nW head.old head.half head.same) :
    Diagonal T (σ (0: Fin 3).castSucc) (σ (1: Fin 3).castSucc) ∨
      ¬ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) true ∨
      ¬ajq T head.half (σ (0: Fin 3).castSucc) (σ (2: Fin 3).castSucc) false:= by
  simpa using bOO prior σ head lookup old half
lemma aTO {T: Finset (Words 4)} {d: cP.Data}
    (a: Fin 3) (e: Fin 15) {upper: Nat}
    (h: kT (b9 T a.castSucc (Fin.last 3)) upper)
    (ban: upper.testBit e.val= false) :
    cP.a8p d (cP.encoded d T) a e= false:= by
  cases he: cP.a8p d (cP.encoded d T) a e
  · rfl
  · exfalso
    obtain ⟨w,hw,hm⟩ := cP.awE a e he
    let k:= w a.castSucc
    let l:= w (Fin.last 3)
    have neq: k ≠ l:= by
      intro hh
      have same : ∀ i: Col,cP.sP i.val i.val= 15:= by decide
      change cP.sP k.val l.val= e.val at hm
      rw [hh,same] at hm
      exact (ne_of_lt e.isLt) hm.symm
    have idx : ∀ k l: Col,k≠l→ jB k l= cP.sP k.val l.val:= by decide
    have hj: adjacent (b9 T a.castSucc (Fin.last 3)) k l= true :=
      (gP T a.castSucc (Fin.last 3) _ _).2 ⟨neq,Or.inl ⟨w,hw,rfl,rfl⟩⟩
    have hb: (b9 T a.castSucc (Fin.last 3)).testBit e.val= true:= by
      simp only [adjacent,Bool.and_eq_true] at hj
      exact (idx k l neq).trans hm ▸ hj.2
    exact Bool.noConfusion (ban.symm.trans ((l7 _ _).1 h _ hb))
lemma d2G {T: Finset (Words 4)} {s: Finset (Words 3)}
    {d: cP.Data} (shape: cP.Shape d s)
    (exts: iW T s) (P: Words 4→ Prop) :
    (∃ w ∈ T,P w) ↔ ∃ i: Fin d.pts.length, ∃ l: Col,
      cP.encoded d T i l= true∧ P (Fin.snoc (cP.triple d i) l):= by
  constructor
  · rintro ⟨w,hw,hp⟩
    have hs: Fin.init w ∈ s :=
      (exts _).2 ⟨w (Fin.last 3),by rwa [Fin.snoc_init_self]⟩
    obtain ⟨i,hi⟩ := shape.cells _ hs
    have eq: Fin.snoc (cP.triple d i) (w (Fin.last 3))= w:= by
      rw [hi,Fin.snoc_init_self]
    exact ⟨i,w (Fin.last 3),(cP.zV d T i _).2 (eq.symm ▸ hw),eq.symm ▸ hp⟩
  · rintro ⟨i,l,hi,hp⟩
    exact ⟨_,(cP.zV d T i l).1 hi,hp⟩
lemma aBQ {T: Finset (Words 4)} {L: CZ} {d: cP.Data}
    (prior: O5 T L) (a b: Fin 3) (hab: a< b) (head: Head)
    {options: List (Nat × Nat)} (lookup: L head= some options)
    (old: b9 T a.castSucc b.castSucc= head.old)
    (half: nW head.old head.half head.same) :
    Diagonal T a.castSucc b.castSucc ∨
      ¬ajq T head.half a.castSucc (Fin.last 3) true ∨
      ¬ajq T head.half a.castSucc (Fin.last 3) false ∨
      ∃ pair ∈ options,
        (∀ e: Fin 15,pair.1.testBit e.val= false →
          cP.a8p d (cP.encoded d T) a e= false) ∧
        (∀ e: Fin 15,pair.2.testBit e.val= false →
          cP.a8p d (cP.encoded d T) b e= false):= by
  obtain ⟨h0,h1,h2⟩ := cP.coords a b hab
  have g0: cP.aAu a b (Fin.castSucc (0: Fin 3))= a.castSucc :=
    (congrArg (cP.aAu a b) (show Fin.castSucc (0: Fin 3)= 0 by decide)).trans h0
  have g1: cP.aAu a b (Fin.castSucc (1: Fin 3))= b.castSucc :=
    (congrArg (cP.aAu a b) (show Fin.castSucc (1: Fin 3)= 1 by decide)).trans h1
  have g2: cP.aAu a b (Fin.castSucc (2: Fin 3))= Fin.last 3 :=
    (congrArg (cP.aAu a b) (show Fin.castSucc (2: Fin 3)= 2 by decide)).trans h2
  have C:= bOO prior (cP.aAu a b) head lookup
    (by simpa only [g0,g1] using old) half
  simp only [g0,g1,g2] at C
  rcases C with hd | hs | hs | ⟨pair,hm,ha,hb⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr ⟨pair,hm,fun e h=> aTO a e ha h,
      fun e h=> aTO b e hb h⟩))
end jG
end
section
namespace aE
private def low (n x: Nat): Nat:= x &&& ((1 <<< n) - 1)
private def expand: Nat→ Nat→ Nat→ Nat
  | 0,_,a=> a
  | n+1,t,a =>
    if t≤ 1 then a else
      let op:= low 2 t
      let t:= t >>> 2
      if op= 0 then
        let w:= 4* (low 6 t+ 1)
        expand n (t >>> (w+6)) ((a <<< w) ||| low w (t >>> 6))
      else if op= 1 then
        let w:= 4* (low 12 t+ 4)
        expand n (t >>> 12) (a <<< w)
      else
        let w:= 4* (low 5 t+ 4)
        let k:= if op= 2 then 8 else 12
        let g:= 4* low k (t >>> 5)
        expand n (t >>> (k+5)) ((a <<< w) ||| low w (a >>> g))
def hex (tokens: Nat): Nat:= expand (tokens.log2+ 1) tokens 0
def words (w: Nat): Nat→ Nat→ List Nat
  | 0,_=> []
  | n+1,t=> low w t :: words w n (t >>> w)
def deltas (w: Nat): Nat→ Nat→ Nat→ List Nat
  | 0,_,_=> []
  | n+1,b,t =>
    let a:= b+ low w t
    a :: deltas w n a (t >>> w)
def grid (wl w: Nat): Nat→ Nat→ Nat→ List (List Nat)
  | 0,_,_=> []
  | n+1,ls,t =>
    let l:= low wl ls
    words w l t :: grid wl w n (ls >>> wl) (t >>> (w*l))
end aE
end
section
def P8.yb : Nat := 0x580151c9627ed7b10f1681490189cb714883dc00321d9dd67760cc073601f76a39b01ab9fadfd6457b8ef96e804fe14ef034b84f9548020c173efd40eafcaf9131d801f7017bb0115e3603b75f13aa460041f644841794090e4b22d201c76d1b0d803665b05b7c363e10c2080b4e492d25fd9ec586b01bec09da5699813b44e00cbc4b027700033d8807dbb4cd324090f1a4d86cae0036ed9dd69099e01f5e943a5e0c6701e38413c221e07f1c0c0a5e3a07272d86caa50052f3f870107c0a1f024b4882bc37bed09adea4203639621d2bb6267c212ff046b92135a5916b40cfe6b00183b05fe1bbf011bc3abf837cd5159605b744c4d211203a75481c9dff1e0207c2c6a36d57c4c068f402b72c885740307603b77407472c8cf37f02e0ec13977413fc2c00cf205699a01f7cffc82055c64310400579092e986c01af9d015ba20a452b1aaa374d3956d52114ac22886a908a908a21d25c53a74f93a488664283b7f9049fc162e7a8121e0a4ef8167eaa1f07ebc4b8013f1178c000b78033f0628029e6b0274025e018f60237601b74aed22fb491148bed5da21150cf15f79356ab9314078037e21ae017f00cfb3f8dc16f10d700b0e389da00e39147a281f006fb68843b4017e019f6583f5e2400cf800af6400cfc18a00a79ac03d00c7f500e3a4d74d57ed24aba6b08303826ea500e3a4d74d57ed24aba5595fb4d7508002882fd02b7b8d39ce73a33a74e738dc402578df704c62405ce0277e7e9f8081ef653b583f5e2400ef0057b20067e0c5b27118b903238089e057f745d369c14a4e980d5cfd6880cafcfd3f0173dbce00a5c033f8018fc30d12b867b084022d3825a604036e49fad5c322a8c31233a4018f7f27d8027cf550067e0c60c0014f35807a018f295293daa6ba6ab0f252295656114d75000cbb3c0085cf51e913df81bbdc2adc013f80017f0456583cbc9698102b7f801bf80038043ed015b80c1e180043ed5b0096ecc062ed1487c46bc013f80017f04565816dc05ce01c76c68d2c5a405cf462d0d24b5ac9fbde020783f5e762801fcb213695a201dbf62b5f8fe0207bd6e9973b14009a334070163c032fcb0c0f5b0096ecc7caf0037004fd104565f3025f812bd808dd820dc969810243b011bb07ef8523d90c047e01b701dfb34e9d4674e9d33c4c0237f86e1aede401f7e02c780c1e040227805bf9f33d00207c4801dec0136205ba1b96054458601c1c5ff2d028081da1e380bf8178589d3d0313905b62a1fae739ce73279673e3d42a7eee21f32a00efb21d04c7a2484b639001efbe8e4616e996101c7c02be4924920ba7ac125a49812fe4f018c14bf060701e3e0465c87d3a3256010f542aa018f025398105b62a468439ce9ce65134e9cf8f0e80c5dcffc034a1729cf849bc0f2fd4050ec5fda09d8a20050ecf94038f1a826f9d6cbc937003580982c3d01cde700c5e73720095c92d0937c4a2224055379ab2f24c248d471830229825b2f5000bf86b7add32d286d3d8083c13ae00ffaa9430fb61547200263d6280e6f38036f069cdc9c49e925a126f64a33937e50c225e0ba76c02576d75b00afc019ec04c729cf849bae009c05e361069cdc9c49e871c8225e0ba76c02576d75b00e1d8098e6607062bb17f404cf4031767ca01c78d415b8027e8005fc35bd94cb6c209fcc7484018f200087c802ef21b4900d5c068ffc9dc43004f820fe83da01cfe00cfa0f689e6fd2c07c7b79c004017e00cf008fe080021f2009bd521b854f6176a1c53ebabb069cfa2acd0a9242b55500e3aa0edffe7883957602974892060709935054ec013e019f86b7add32e3239812fc80086e451ed0142100a1c97891c4b34925a3bd41fde112f0b8bb49ef5d095e9510bb05e9adeb74cb6fa196f6f502ff8183c962a1a056cee5db005fda480f3c80068edb691ed0084725acdf3727127a496a2ea290f01aff0235d8139d8052eda616705fc7b0f023760edfe4112f0c1b9981c192e49030384c9a826f352c380707848fc306e6607062bb4004cf4031767ca01c78d415b8027e8005fc35bd94cb07d7c4b9904079e4003476e24c86d0e80a108050e4bcd39d10687824b5133f8660a44024d82867f1007df8111f020113c805417f0173d283ebe244013e009f303053a20023f8e4ac0117f72a4f553d4ac0bf674c35484036f4ad573e4953c300e3fb01be45f20059b366789ce6fc033ec01ff44031e155e00afd049028bb7cdb69c04073d304968121c99dcf8067d8077e017f6501f3810dc20693ba74e9d3a669fd7414f61c01fe0503bd94046e018f0a020fa0b6678980cddbe6db4e02039e2092d219ba6cdb374de0c88d802bd9410afd528508400563a3a8419619b678ac22ea8c0f9f424fe0847017bb8952b8e3025bd3813230d8eba62e3fd7de8043dad830cb2eeddea9b3c01dfc15da6db51800ac7474ddd0b509007866d9e2b0df699e2461784cbc108e02f7712c1c604b70103b230d8eba62e3fd7de8043c2e0c32cbc30207d35fc070f07ebcfe478388c017eca023700bfb0a034cb00bf014bd33c49550b3ed36da8c0aafdac53a6ea2d425d4019b678a3da6789185e132f042380bddc4b071812dc040ec864e98b8ff5f7a010f0097e30cb07ebc65fc02203749fba1daf841fd4807cee1001f7bb45d301abf71fcfcd59526b2b2dee1960fd78c88488668ed0c1f7a009fc0083d971f1e70093e4004373d47a55542c0b02c0aa858725e2410934925a3a591105b85c5da4f7ae84af4b1c7b7add32c270edaeb7c81670ff0b8249dd006ec013f80097c73b7b19b2e03f1dc641a9d814023700bfb0a032f94c9ee19542bb58a2d85f6b14e9ba8b50c8ea00cbb3c5229a4e25ce60085e4040ae0010bb73b0c038f8742b82205816639054bdc48e6a7440089c96ddc300e3e1fd10339f8dc0bbe03af9405293ddc02070173a54a47009dc0fe018b0dcf1025f8283d4583f5e25cc03ef4e8043fc954828027e449808ddd30193a2014380c5e806eed44e9f13faabe720017e014f0263b50a2eb2bb9311fd300197805bc950dbf5055b90273c01738099e4415fe0013e01dfda806be9d3021f85006fa266da563807a78940283b00e3ab1c8296fc06fec052e0dff9ec05004fb513ccc036ec05af58a54050e7bc9d043013bd300db9a6af07005f8113c038ed42dfe0013e01dfb36011fe5f4041fd18f7474e9d5da015bb66db500ffc02261f7e4aa6789d3016bd629501439ec08a4805ae01b7a74f89fd56aba2edc015f8013bdcbaad00a74983b70057e004ef6b42c01af012bf2c0197c2840b00a7de9cd38f12156032f47a3d020af4403c701a3b508de90067e532c1f8ee25cad00a74953008fb0aaa414017f22400ef0057b2025f8181c051f400227900a88bf07e3b897da014e04ea54c023ec2aa905004fc954cf13a602d7ac52a02873d8114900b5c036f4e9f13faad5747f90c53c011fb780cae492484d00e3b79078fd4027f089fa3cded9b6600efc006f76d1f59a6d49ad2d2d2d6b4b4b48095d9a6d0a1081f95fa804fe0ff700a7a3cdffc
end
section
def P8.y13 : Nat := 0xdada5c78c666074040f3be8b71fa0377d81dec033e010f8417114d600cfc03eeadad0b4417ac08e1e1d4054f54051f41ed00f47004f9a9ed11e19c05bc9b062e61308fc0c22b0edea10ba22c93720334717343d301eb88adc11ae4036e94084e4046f001ebc0133910f5872a87958040e7b40227343e626674d7936cb2d897ed512805eed0c72a1d34a132857e1dc00af47c9b9019b8109dbd1c0bd8742ce08d7201b74a042720237800f5e0099c88799853616566c01b73da01138085d9ae98080d82da5fab6b0c2586e65d35718e542ee839828861aa93e40bef800b7b2e27a9f2f9c584a30feb80c3f1c58c501e78afa2fc8cef402d459a2ce269f5b8879c84a093701ca01dd0fc028765407249a242c50216705da5825e6ee81074cbd20560360007fe12c60f718ee8425d1c7dd1f46ab5007dda1db8b55d0f0002688e00efc067480759192e425066380c1e01e0925f8b1081d437ba092089e7f01b040ea9b402d4596d19c4ad20044aff0e949c1b0fc03f7e01838115d842e00efc1006406c05820c793fa821307f260ff3e389cd7f402d086cb87e00efc142754600cc04cfd68168bc803e790058ec04576db12938361f807efd8901e1d401a5b575a24b06fffb3650057b6a76ba9c6e3070001d617e0084f61d842fc8013e6a5a88f04a0d92938361f807e98092571a6c0198099fad341e02f82d5a803440393bf6cf934815b5cb32f43c10f456009feb2da33c24d2c1301f9870c1c90213f527278419c029f20157c09bfc4d3ab44a056df40113c0b0f6e81060fdca184ba80d5fa623230983fe1de009f352d96b035f8087fa0afe132f384396bca011f6ec2043065db01d8e49487c480fa2f200f9e40163b0115db6c04ae22d70633be5c020f00f7f78ffc258c1ee31dd084ba38fba3e8d56a00fb96d5d6895869b006602670113ca05f9e00307022bb085f0003bcce9a9fad165b4672926960a23036cf936a755b5c001f996c1d8050ec04576db012b8891c84a0cdb1ee31dd084ba38fba3e8d56a00fb96d5d6895bad80330133f1628168bc803e793f24924d3a6680c8ed579ba31dc027f2da33895a401b67c9a40ac06c000ffc258c3f06dc9a6a6060e107f069d17cae8b2c1bf370073f00cf9ab26850a2ffeef2807de9b20077204641d1f00c79684038f08043760287eb3cdf8071c03de728703bb77cb07ca0f95dd66ca4d9694337e2de128436a2346c001de400b7fab720d60b945db02bf20b40c8d70107ce8e91c952b4801cbf77710e96249a32bcbdddc4347d4471816fe2d9022d2700813ce4e704adf3329a90b1ff050857b2037bf544e9a3fb24869b4d1b3f06f45f9048e356528a010f015faa023053a075f99e10a5d0e2f3f51d2392a56900397eeeee2948e2019725212841d0191c933b47009ff82842bd607831249308375171b8071e91c6d6df2e41ed0827e7ba2a2007f8027e13af64988106ec0307680e1e083e8b205e03d74c13ae7eb7425bc00efdab0097c04ae04af4adca05d765c32897500dbc1525ad0180e4924044e7897437fa2b09d78065c087e00cf00fbb2fe1a828235af02279eac0300030b80b9dd1740027e5bb22a33133c078f215fe900b5e12bf69024380edc0a2f09b7800cf00b7b0097c275f8a01f8924b5a01c77f584137e53b22f7293ac8004fc0b3f201d1e08be88032fe0ba381f8f8065ec134f01ff826fe157f8b60343b905d4f8a02970303b6d4a1fadad0b0b5f92484c91a16021bf27cae46dbc9d34937fd5a5ec046ed804bf190409be0e7f82df9041a03b2ad0b592eb407bdcd36603e7027bf5025be505da5b282841584092492490990b4086fc9f2b91b6f2b4bebbe75802bc033ef0c8b01038099c90057f8a48512363847500e3b9005ae0407655a1a03da280f7b9aa603e7027bf5025bc9f9e8bb532b8165d2f02adf9035e978f514040e02176fa6102c5a7f04518669bdd03a9d89d2003d2016bc251e49692d47c3ac2be170fe802dfeacba8139f412d0e026108e81e0347400fce8a300322a28070f8437c0ebeab020bd5a6e34eee25ceee3c05477410062e6c570397821407759dda144460ee56ad458515dbc17a4b6018fe801ff649a1448d8e11d4038ee4016bb1246890dc10ef1b6a50fd6ab70042fc4719ce9901d3b6ce24e0727024340016bd0029ff5b6eab01336489c475ba439ce46e71b0a3d9cfab3bb47ad084dc3f288378e94025e027965d86e2a08be15072e00a303072ec4e73aece7d59dda3d68426e0486e08778d80c9db8c404c6f063cb9bfc016f6b6eab01336489c4336c3674cce668439ce34e5a7f8019f82f70fea2c191fd601420009f200a0b9f07e3a520037e015f6f899f407e548602776f89a7c1771aae3414544e70f94ed80d5c41507b4747004afd313ba9a49ae975b49ba7027497469be0158a28a83da0410f01f829c1e02d768085c096e481d5dfc5e94036f8cacbb4e9d510015f03a72b001df93d413b10211c65ce0ba771a0d5c017fc00cf49a8b0bc3814fc090ee13dedc5e0022bfe2373ba37747129ce059cdb38033bb48a3427b1b81653c6d80c5db8c102edb1957e09b07074fb0017fc016f6b6fa560f63367a739c4336c3674cce71b421cc01fbd334c9249a64924d3a74e80c8e499da3804fe10978d55769cee0aa1be302fc030c2603b77001fa5011fdace8027d9b5d3a74f91940b749c343dbbcb02dd24d103fd018af0006f805bc2eb00b7f8723c082e07277f9769d3a01cb901bbb36cf14138fcb29d3ae59fdbb658043e70027c06ae90183cbf80eb66c038f0017fd6bc9e3eb426c12ac539ce34e6a80d1fb8a5a1838500efdc9f88e48463193aa700efeed4e3e34b580cde1802bbc7311ce2595a3fb80b7efa761f92016bc114f4c4784c1c027e8a014021e012f644591a065123d248ec4a009dc09f8bd15013d0037e8b00013e05a70b1a607b2043754dd124920447ea499ceb80abff9002fd961044e7e3805df8089a100e5e736c8101e71006d7267a8e01dfdd6da9df92108fdc132e02f701839091454b4b5a8a8b2212057ee9bb081f9682f5c284201f823a1ea1b8f20787620c08c37ba84262225d71d059b80a1c04cec032701bbf14183fd29002bc017ed96c14be0a4f6fe74679d5d8187464d3753a68065d9bac0065e83d8d105b8321c174ec608e078767e313cffac22956fa760334aca6ae295800efc1d759e30ce8b21990e8b5557cd6f7e279ff5a8ced60400af806fe8039eadaf28638b1ca01b58fa01970183902fbe38fe0786345807bc07aecf8051f8e2c6280f1c060e40be94
end
section
def P8.y1a : Nat := 0x44b3d2e1c717ec3ff824fc938a514df7201bb07a50443b9eb2405e7720211c036fd5422e93240c37e20f7771e1d203872605029ec50fc5b0423c1c4ac226c360c871f45ad4bd4d32e48311d10a51d2068bf25eee2387a04c00e0f0818869c0b0e02976448109c9090c6e02576a2ef4b5a06cf4a76ed02404778539005f84f21ef48057fc814fe03cf019339d89ce12d39d07b404c7248b75db80a776c7cce32c705eba0d9c036e93516077f33c85863c760104eb2e9d3e574e9f2266dccd9cec4e645339ce1e73e225a0749da3804fe01974501148f8c0fc631a342d39954082e484a06a22f9cec31d0c5cbd880d4ba74f95d3a7cb4d1d316b3d4cc03520b8df84e5e9116f4fa3c18716223f400c7e450aa2a9c525185e1e8f47fbc00cb90d808bc3a4dd120a3c687201979c0a078e627040830c5f08f38101da580a5dfcff768c04fc1f8e01f7680c1df94e01b532a84528e8e0095fa627753493cada4dd3813a4ba34df00ac51454755140b51c13f14443aa1071dfc802df067796238a490a93cbbbecad1959769d3aa237a72c47e617c723a771cc3a260edd019bd0081d9a4725ac5bb46353694df42946039708cf87cfe042ea0607203f839e1e02cf03c39694d33ac4be52c71595cad8ed2a33970b816781e1cb36e716238a49a043c341448b1e50fe00e9e0eadd83ee70d101d5510916988224362091ce9a028034b795d00a2c37fe0d8cee018d5717d4e11c99d109169bb05cbc01d3c1d5bb07df9249004ff00bde900bfc037e401027eb3f8f3a1c1810c1b36956e9a5bad803bed6eb36e0944c4aaabe6f113b81ae9ac93401a49e5743f22003c056e4b420a7d59a6ac07438203379ce3e9d467fc4a10051e900f7c076e48047c031e4c0018f49b02c01978e82bbfa3eee86a00ef6f9b6cdf5157ed800a3d26015f039bbfc7b017c18ff02c3d840b02c410fc2cfe0cf7620113b0cddb011b686301e5bb0827c0540b1dc43a1eb896058161fa9e04241822400304c109a01b76fef46f960085db3fbf9ac0830033d96ec209f171420898c3f0543b0a3f7076daa136da31283000eb418ce2834027f08dfb60cb7784ba84f941f27cad0bbe02e7807bc04dfdddc400e5cb4b5f90ffa1ff62984475e4da446255e27b8e23154273eb60db01cbb6cff4e014fc14004ff3b11b00cb9ee4acdf747c158e803fc01ffdc7a1fc5d30f4e9b55da2d66b0dc54925b671670363b2186bbe7758040ec8a47540f9c0a2a1e6d22312af13dc7118aa138d1c8dc8dd337cdb66e73eb5d00fdcb274ccee9c027f9d88de23974f72566fba3e0ac7401fe00ffee3d0bf181c7a88a023f66d10e923430077dace8027d9b59a642a64046e01c7a6bc4642418fad09b834cd3a7dd1c71c69cd501abc21d0f530c23b9bb4382d248ec71c7d392a2efc04cfd47acd856e708d43c027ffac0e6fa875b3601c7800efb5e4f1f5a1360d2d4e738d39abd42f714b42f761403bf67e268600a70c6400e183bf28308b21f5a42a7015838305c9c5800c173ddd18060efebe56fe17601ef356c025fa6d8085f7ac0bee69b49e8e4e8033e9bf153974f3d64b1480b9dc846292045700dbf53e4b0e2d04196175a724268139da7fd7600df896cc83927c6c7fd3a98499969231e07804bc013f75b4ad80f5dbba466569b77492360c389108372104412f712028f01de16b0e7ae224e037782f3c9c586292943f60af780fbc0ddfd5b04f3b5017f8bd98263df006839fa2904c3d82e5c900678077e63e80a1cc821b3daef2fba817bd1f870e06170193b4b22d6b604b5ad00e3c6847a80af8028781d3da41bce4b1157e7f8c109f6811bf0302bb8089dad2d306e29696b513493c4feb24ffdf8b084faa141f85a62d0feb3fe3803be0027ed64d535cf5bb2b1b6b300dbb8d5ee8daaf953412129e627f5f2b30b3e2b2047bb2b60040cadc977a0eb367b890141a5b43530933c376044ee0337045bb9ce7380277712bf14da4d4a393a009fbada56c031fd7a02176ee919952ddd248d83c9792e988e1e5f8c262d66e81c7446d1370038f12810eb87fa70087de91f680c1c791730620ac70440e0ca77004eee257005a584107606de19b5fb7b5ca12b07b2b0a9712a71a9d3c13b39a3131f463dd19bd1f4685d34ec71f85fe1fa410bd5583e75880a778117c11be04472d6a1a3c2a2221f0287a1e9c2a21028fc02feccccc714a27e0286043d0c1ee1696f0018384856669dc6ad0183853820d569b60217de8089c07ce69a509005f802be534a73918a5e92534954882aff04fc3896980480f921f12c9f2b40778099e42055b938a5b6a024f268b1f0a7781a1c0d6fd4d06ddc21c1d7075c3fd3b688fac025f0cff926992490263aa5b8a4f283a74feba7fc111566eaec4d0860eec03e78db59ab820ecda17d1a7638036f58a376a466cf33a2560440e0f47712b802d7104543c7ba37740e1131b9cda73aa196967d0087ded5d645580ab0a9e4bc419db5e6b810b1661be2944f135ba1e9c04cf817ac9f838b45ffb701ace14d00475f0087ce022ff0183cb40a0207687b87dfeda4d9eb7ca6d67644c02678db4d0370dd1f491bd1f4685d34ec7006deb146ed48cd9e6744ac0881c1e8ee00fdf806aefc10b0e8fbba22837fecbf4649d0607c2100a1080543a70077cd4a23a9b4e75432d2f3ce0137f14e200afe480c1ca4496d1475fc21c93a035700fbf0283c92481f1e83f2e494f7e9efd3df82c12ec7749040202b934156d39d50cb4b3e8043ed6eb22ac055854f25e20cedaf608181eb7ca6d67601f3c6da020771d11b44dc00e3c4a043ae1fe9f9357eb0097cd4a3f86f47d1a3474d3b9ba8f6b146ed48cd9e6744ac5086dc1e8ee00fdf806aeda4d9f80419acfa010fb5bac8ab0156153c978833b6bcfa3eee8d1f47ddf024bf035f818ddb044779ac25bb447431ae94273d0a89a94cd956d39d50cb0057bf17032a5b246a026e269a0486fb4a0faf0982ede4559568cac9434674852fc2017f824fc9018394537c096f44198f0669d62b34b5b74253b602376012fc
end
section
def P8.y1d : Nat := 0xd30133f7dc5722aa027d160673cb4b60d6e2b490303b4b5afecf626a049217cb62aab4662c424509910497860d326ae9a0183a11bc76024f876f80ddf1904300ee033f7607ef837b80dde041f4c07c05be977f81f9c0d8ec8c55e8b412a98047c019ec017f45043595bf8f03acd38e36d3c57d77492fcefc5dabd0219ed6e4054f0147ba2604c6d9b6e3693e50857f5b371c67ec22461249809d33c99c57d600bf4edb0163b6008076e31fca6050dc6db6d57d448e0dc6abe6df36e3e49f2bdce36cba7caf72f38de1d3ea1c8dc6e8243a74e38feba786df59835e30163b20403c804a785dac1aba68060e824f0113bc5df341efe5b0739a02875403de014fa74e9d1bb45d46e7f9422ac371dd72006e3c31c0106b92abadb4392c527808df176105bb66d9b66ddabadb6c0371dd72007ddb8db71b6e3a3a81d3ea1c8dc6e8295d38e3fae9e1b1865e34b29b3007fdeb203c3c5604032748c61d349777740183a097f347809fc069e01f76b604b5a4b4902a3925a5fc7e037784e7d90409de014f24844aad6f52d2410ae3a5917edfdda46bc0e9e41c8e49c5282dfa5086ff201bb80ff8276827569a7189248ed2a5f3664340300010b91c8463b9950077c279e063700bf807bf140fce1197bc0e9f4c96f1359340ccf4dc6a97f5a1dbef9138da2801f2b30afa2ab2154d95345bb410d012b8057d22c61e92fe02a041d5a8ac038f8a6874f89e5dc49c50163934cd3a70e5402b909732a00b622c4225569a7189248089cbe4a02379d0187806dcff9e8ade01eb8e9382932419afce739ce730163f3a681e74584c1c101e0a0704039263176c013e00cf6d345ff816f85f2e0d0f2492d6a037e108f66d8038ed9ef114d14036e025f66a0c9aa0844f292717892923a312ad14d375049f4500e3d536588641772be4da4da4dd1c6267c0019f752b961000abf9910089d96d7e8161e8084ac95b6eb4064e5a805fc5dc6410aabb81efa2a46bc0e9e41c8e5b8a505bfe808fe4b04e5c092e073f6226159f0867b48111c05be013f31a80b02b2b22ac4c68d19589131225acab131a342ccf940c2107ef7a2c7d1fd6963e4c7605e010bc68d02ff0243f57f77c2bfe0257009fb80ed7249260810f005f90973401df086780cdc06fe038f84068f2752ac8ac924923631559562d8cd674496b5a49344fb2f44adfc3f8043e645a4920c5c82b9203076559a02676693d5a4052e02b7a397dee024fc0e61167a0fdf9116f5ac04ef01e7c002de013f628460303c224d816867ff7c318f60875da4101e04ef62080b4f00077ce984204e075897c25ae05f700af9212678097e042bc107e013f2600220cac8ab50c8a455a4924a1a86558d0c15d62ca20ad1fc022c6bc5b19ac492d6b4926087606cf44cbd2107c80a8e0377a09900adf941a043d1422fe155039bfd96156a195625560a498d18c4a24d0924bf8ec0d9e8997a420f90151c06ef4132015bf2834087a28433c066e037f01c7c2034790021e013f2ac8ac92492363155957f038fe018f924938bc0337eeeee20517249306924924bf9be101f9dbfa03b7603577f714f93e4d8c067708878433c045e04afc56c2d2022792068245646e46e477f8e0ef0015f01e3b226a1a88362d0c05ef80e3c051f0357a0857fc04ae013f701dae4924c1021e00bf2124a00ef81b9c0bde02f7600e3f40bde9b2a28433c23d61fc32051a321b1dd8e7d7f4794501278411c92498177db2002bb8065de002be03c7644d435106c5a18050e5a5ad811560680ebd268c61e92ab4d38d4c924044e5f256fd680010b806dcfdafc59514217e968f40ade015f6df47d1c202c0adc4926e50e33d49b9247c02e77dc8b0ae9fdbf8a2b0c390000a1d568d1a31340794040fdc5a1175177253f5380dbf2b0760267730d96ccf5a0227801ffc30053c1deec032ef95986fd155841154c2d14d16ed05fcef0513e00af9d88c02ff0044e941b83d65577edd7caa863f57b14093eea02e1c924b4c092d202014205fa7a6dc7a11429beeb004a7862b134902d3ba74e9d3a74feb3103b36c01c76c040f1805fe72fd600cfc1f200fb80a1d5540ea0129c0fcf1a3469645a42b9ce98081f9d0612766d8038ed8027c015f3b11805fe37efd7d6ad28a0ac1d0183b468d189a03ca0307845d67b03f4b809ddb5597f90b88b9e8038ec015e00afa21805fe37efd7c011fa082b00cef40794060f08bacf6080cf9d800ef83f7cc1c60897020bc3addfb0ea048700cbb0abe10970227b7fc55c04eec80f0f4102639005376de500021700db9ff3d14235f57600d5e009bdf0053c88e01e9dc8dc71c4bcc8c02ba602976ddde82b17681f9c97ceed008dd81fe2498444dc80081db91b01a3be0143ba7f6343d815fd8fd2721bbb9a00ef84e1da96006dc02deace8e920e3774fec681727efb90dddcd0077c0e3ec0c8febcaccff1bc5c803be8a99564bc4387a0b27d325bc4d64d0333d371aa161bc2580d1df723c9d3e4d9eb6050fd1301dffbf421be8a995003aa805bd59d44e9d3fad306c2b2c38153e1d4969645a60cdf0967d32a04ef9d836f9b7cdbec334d9b4956d1373930103b72370064efb91e4e9f26d8eb6d2b314781e7d89a095764ada8537e2cb6a3f996d401df4a11dfa65409df3b06df36f9b7d86526d255b44dce4c040edc8dc0193bee4594015ee9f26d8eb6d2b314781e7d89a095764ada8537e2cb6a00ef81d3fc94213e8b900c1c02deace802bd15b6436fa83da001d3b72370046e95f723c9d3e4db1d6da56613700af802ffa8063c032e03af82a40fae02b76d0103d08257e2fe378b8032e6b1704f21d6e134030741d3b6cc035f038f809ffa8205faf2b32ab809dd901e1e8204c7200a6edbca02b040a1e492d201bf4973cb36cc11af080319f93e570e4f937df380c7e071f013ff5040bf508caae045703c3d04098e440082edb8a021700db9ff3d15b6a908148ffc
end
section
def P8.y22 : Nat := 0x12f3e3f68b2a5749baef70063cc05e3b110e5ba4f50f90099c070f3f9fa0fdfa113765480aee06576221cb749ea1f202f3cfe7e83f423cf3ae0193c0cbe04e703f3d04ff4d8ca046b8211c0b2e05fcf92b00e4e4925b1a8282a3941a01de74de804fe10a735669d4e402870147808be571401038081dd505331b95fd60287602d700dbf59d4bd0403bfbf4226eca90fe4203f3b7f4076ef8064efeb34fa87c50f600e1c036e2c27862b1349036396b458ee04777cc062ef9abcabe776b88078e484a23c76c033fb594d9808bc29d6a507f3569014b80ade8e115bb0367a265e9083e4054701bbd04c8056fca0d021f81cc22cf420bf76a00bdc06ae01b7680c1d93087c9f281200fce7b401f7a9ea7c219ff8438077e110704b3b7f4076ec06aefee29f27c9b180cee112f0bbfe2c6447c88089e481a091591b91b91d2ad432ac4aadca9f2c2511f2229c7680f1d8064ecd27fc07cc137775cd80b5e0002be0018f00df92940b02ab30f90ecba13e4c032e59dda65507c7c98065cb3bb4cb94807de0825f803fdb8c06efd1d0109fa822dc96817dfacf6bed19b3501ef80a1f899ba601c76c038fc539ce402803eedfa060794c038f84eff2d9f2b69300e3f4bb382b5274c01b76e1a40070e7acdd0065e9d03cfc33de5a5b0098890303c1ad312bbae6c05af00015f000b7c0a7494a058155801971d013bbf9f60a02f7680a1e000671c5801971d013bbe4c032e59dda65ca403ef03f6be2803be7a105f6da9f5a100d1d806dda01f7e4c98434b1c010b920068e04a73da00fbcef1c03bffa111f2cdd47f3efd0837a5280cae01b76d9b67413696194b1cbb1c010bd3a60173b480139d9807dc1fde19ef306c0262240c0f008c4aeeb9b016bc00057c002df029d252840abf9262ed77ab4402b701e38db1df19c3d15590aa6ca9a2dda08680ebd22c61e92ab4d38c492476952f92b7eb40a419c3d15590aa6ca9a2dda08680ebd268c61e92ab4d38c492476952f92b794848042e01b73fe7a2873bc021e0d9f7f580bdd194eb1afb6d4d78806fe04cf03a3b7f0828007dd5bbff5808bf1237f81cc22c21eec0005df1900cdc08ee0317abbf6ed42ed04ac0ffac045f891e77308b4b00657016bf5a010eee0181fa8ad5c158efbf8fe12500b1083f0b99c39d0cb94807de080570067e073088f18a021700db9ff3d14f4221f016df4fa7844fcd4b50187b2018bc4807aec066f02b6e49ade21c8d8199d3faeac2192280d5c8fad3ad4a105673301ab8065c03effc08a627f5bc45cba4e004fc23ae6557022b81e1e82447874404c722004176dc5010bc083fe7a28579c227f407e73d60c89a86340cab71fd923a0a0d139bb36c03e78c04bf074017e02378014dc92d01bb80ede8011b9ff02ee86cf60413f1550108ecf132dac0121f9591033bd2005004e20bf4e5a9a80bddb00067818bc96c095d1288e3cabaa723739c8c49e57f5d0f9e800efc336e13cf9fb7fd9e8431c131e05879c02770513cf6dc025ff61c97a77bfd82f3c068f39c69c01b70113ce71a7519fefe1d02afe47d80a1c069e6b0802278b10403b71a247e023f008fa58400fbb90050ef809eeca8082ed00e3f545d3abbdc02fe47df1008fc041e92b003eee4014bb8888111da049768071faa2e9d5dee01fcd90532ffa025f241c8e405feca67ebf8d4146f9fdffd8417db3ac00bddb001cbf5835b024167ecbca0b0146ffb21006881ffa74e8058ed6c09041bd00addb4ade3a2941de04a76069f70132edc694962416791f755588eed3a75400abc04bf4e9d00b1dad8120837a015bb695bce08176e343ef91f6101f4a762514e9d5002af012ff1641d4d8e0e884e880e7ef69b67541c9f2ba2592023769644dde4bc04c780cfc16df00bac14b1e047f71a4bbf5ca3abae880f7c041edb0df00dddb0a00d134334ba1d6aba4949d0065d94e53d78123dc7ca08176e343a38027c8fbafe303c3a20263910020bb6812de041ff3d14f4060e0357a06d86e3e560617a739d5d7c4d8056ecf93c33faeece50778129d8085d811fdc04cbb71a52589059e47dff31414fb8ae45023e8a019f71b216bb10507472dd77b996a082a2cbd7308b74da059702eb82a1f90125faceefd140fce06c76462af45a0954c023e00cf600bfa1dd21acad00e3b4b1c100848a139c6249202272f92d30133ffe2486b96ea222cbd7308b68177c051fd421f7bb10507472dc15165eb9845e38802ef914fe104b41c8fd5570ec100edc6891f847dc1e1f39c68c8044f4c80d5e847e8a08270377ce71a320113ce71a51abe05df0147f340bb87409ee0687c50b05f8ec4141d1fc0457200fce01b79fc7c7420de940bde027f6d92b79b0aea3300e3ce013b8089e9b5b2a0227e45b8aad37040bb71a18de80067a28413db6712017bb60100b5fa9fe5115f0acf83cbc92d25b43ff9e8415e062b9b8c07af40417678996d60090fcb412c5508080f89e5380bbe06a70543b4377a280082ff4620814fc05df401f70957f0083de8a009f01cfb606aa80abfa8249e01003bc06ffd67b7f00d78121c10ee492f0b9fb99c01bf8083e3988e38e0065e3e8c19ae48073c027e4a09be072f04638508402a22fda037700e3c0fa028ffa019735824803dc525900a1c088fd6742e01afe4893bdf800bf00bfb2018f8093cc2c142d5402aed42ed00a95942262490450188036c194016004828548e1253098848c598f606346694885a1016ec025f07f3c005f805fd9183401be024fa18040ec0197696922ed5d8e185da80141e34687b1a3468b4826d6e802bd91836d520187d024c04a7a12312a20d42400dfbd014eb0d20b44a9494e33b4665ce338424402dea980013f4574d1f47f5a58e9b58900207848c529fc
end
section
def P8.y25 : Nat := 0xeaeb3e230a3c02f38065d9340e470103c6eeb6f8d304dc019ec4040b75759f113abf01aff84097e02cf62c58cab36cd9eb67a5af7bc053e00cf805fd94132e0ce766d9b4e0101dc1a8ecdb3624e0647bb801a0f52a803eecdb3014519f0db7c06f3c6613f803bf088019f0323ddc00d07a95401f766d980a28cf86dbe0379e3309fc01df84b400cf805fd94132fe027a098cbddf20ba020fc3144908900e3c73010139eb1455ef08cf8231c268145e31d6da56da5815b63adb840c0b25f33da3a047700f792492490603924c084582bf1d69e7b74027f8187e18a69644038f1cc040457229f7505016bd1b09e82cab00f5d1460236c042f288db011b708181a3f822b48854025fac522bb5a1b007dfa60a0fa01ffc371ee31c17131c65207849b8c6348dba74cd949b8d199b6d292014e9d3ac53a21bb8b0ad1764603beac025f9fc08e41f13840603570b9005f8b450177a4021f45007fcbdc258e2c25d8a960492d02d3d628d62e97a80fc018064103b5a5b02492dc56844118ec7d2497f61d1d638087ea20f04cb90103b5940924b588050f1a0554038f1a1ff9dce8027cb00cfc043e015f02d7c70042ed2692493ca38952f090f8265c8fe3a6dfae80ff019bc300637e84246d876ba104d01cb921128a439c4a348648d31b54c6c2c54c6e226c088e4afd9d807dc01dfa1d48043fc6a00ffc18028bf4bbd7f3c73501e390183926874e9d3a67eba7401f8359c080ed0103ca05b8fc08d78c098edc00e45fb3806beeda904242f1284017fb03d792011f00c7924060e02b77f7f93cffb2290087e018600c6f4019011bb69054cd008ddd3a74e99fae9cf4dddd0107c07ce0497816a26b4b420a10835a916c6842c27b1a200be00a1e42018ffd03fc1c056d6318019e02d7004fb0101cc60103a41421c48209ee24420c8b13400d78cd0ecf003573483818fc13ded80e9d8885c17ef8b0693002f39817161fd1c969d980f1cd20e063f04f7b603a76221705fbe2c1a4c00bce605c587f47702f70d22150097d16011d52010fcb59d6cbdc24ddd52e8022736a009f7c8925bf7005fc023a17a76010c8a4021f459d6cbdc24ddd52e802874480786119765eae05c266f08141013032304e95252c8017f30525e02f3d628084f8a014cd0b41c142e05e7831346b4038f0c0ed0e84a7691c5d6012fcec2b00ca43f5702e925cc240e041f0937754ba0089ccbaf9124b408ce899e12015b9a41c0c7e09ef6c074ec638e8c07702f70d22150097c046f25a81e1d37ceb12fcec0d204710da084031f00cf8151c033e6a1050692cd805eef93e562dd705b3c0fbd8b46a051fc0c015f04538500283bfae9fd6ba03feb040219148043ed010289cd8f001e3b079d04c78076837b700dbdb7500e781ebfbbba0095fbba3e8fa37087075b731d43772c033f0127b26c145f00a907f01cff400d7c4503c3808dc032fc9f50a88df9180cfc046ff03c0572cd9280f3c0d9edb8c68807dc9349390037cdb7cdf71246b4e06c724078e03c77e078053d8083ed8097e06ff271492011f00c79a2efc81b1c90183b4060ed7d134fc8037e023788b8001fe05e79c90101dbcb58a00fbb36ccdd0f01bcf1984fe00efc220067e72566c03ef895dc005e76f92a008f80a7dbcada537c42515500cfc046f117025bd056bb688a9a017607fe012fd015be22e0bb2f4173f444cd97d3b071bb72370070ecffdeab62db01c9c0c3e028f424bc66b67ad808dd7bde405b8806bf4056f88b812ded3f9f0008fc025fa019f808de22e04b7b4fe7c0023fc9d54156559b016d3905a3bff3c029edd0033e03005fc86c7002bf00fbb4aecbd49880bdc038f0068e4901839010baacf8a002f7151b83b1c074f057ef01c8e60fe68a011fbdc60b3304c02576802fc013f8ad0233c233c554156559b3a0770115b6518012fb21b00ffd809fcaac100a5c9005f807bda4066edb8019766d9b678a77f1d8358115e119e2aa0899b3a07701158054025f6904e8153d8065c079e047fa44b9ea2a2209d31cc009200bf042fc8413e922290083de0a04034e24f1b6070701e3af75dc04560150097d1100027d244520107b45008fdee3058040ec02576802fc013fd4b58115e119e2aa0899b3a07701158054025f44400fe474018c5601ff19c783e1dff9e4002dfe0c0058f45c096f69fcf80047e012fa4955d491148041ed14023f7b8c160103b0095da940004ff52d6c496119e2aa089ff01c929b7117f4be45d1d676ae4035f0913ba66c95d323522005cbd404ce4d101a3d6280391b9cdb88bfa5b68b54908933a970107dbe21916c8019e8b0c015dfa7f980047e012fb2113a019bc300577e98e84258ad0ba3eea020f8ba7e1e9e4174041f08a3b7c43a66c95d3a12b00678067f97a8099fbbba70047c021e69d3a758a1fc645ce80607c096f404ced07539629d47b163841082f4026ba5248011bbfaf963223624d74c7400df36d9be01ab9201b71d244ea1ce0041fa02c7a2e04b7b4fe7fe5e021fc03a00efec507600b2e492d026bb374e9d3a4580ac46289c87b403dec8be20827408ae8bc90e803bfbae0194ed093f68e56207557efdd40bae859f00f7ff292003eecf14e8042f51aac15b0728e2ef71c03839dc09ce858f209d007f8033f0002ff1808bd170f8b01eb9ea4180ee9d32496cf92266c2774ed917c413bc033f83742ece01b701e7b0369e401d007f356410243b0117c1f1db8b4b5260bd817a7069a2005f804bc019f53b3b4002bd92c3825402076aa437448c6a7dd2361c847fc
end
section
def P8.y26 : Nat := 0x81ebe103e021783e7dc6cdbec0900d6f59898000cfa6c515a802be0004be74013f1ae8087f4f5d38a255a6fa9925b3a6dbe55a31dbb800dbb67759569432195a183afd2874bc078e4108ec990413c25ffd40eafcaf913e846be8f88e265588115e37411be25f13bc7244639265c73b7405feda3355018bf734b364b7900cde994a8facb125ad215b0ad9eb7d4201e1bdf2420ba90423962239f76c2e7eec10413a00ef84bfc11ae484d6964496819fcd60030760bfe536eba6b7ac9228033cb16aacd453a009f8d62da19525232a89569a2e0696ce9b6ca93d6bc2285a93650c5b40b39c078e31e7034bb42e01cb80fdc096f06083a2212499729b7d9d814c9228033e9be202002bcd604ea54a9a95025432299e8c9306925b7c5563a4bc0071e0d21345b8e35a7034bb42e03c3812dd844e916212499702009f01db8043d9630357c96981a207e536eba6b7ac9228033cb19d0087b3514e8027e32ac5a55654948caa2552935b4e32a4f5af07a5a9514316d02ce701e38eb9c0f0e0467613b8047f010924cb81004f80edc021ecb181abe492606881f643a940c2e7e82cfe7cde404ff202ff69c513411cc4e45249cd8032ee401ff8037c9255afa61d702bb81e1dad840b5b06969011b98c5b66c9aa6e9940af1bc8005bf8e62722924e6c05df0193cf9bc05bf0647c3a85084395c942df3d8159c96041f06038542bf94b00017f2b95b1da54025f3b80015e05876691c96a061768c6a6d86fa14a301cb8c35c174e03c71d6b8e61d10efcb09005bfd156eb95bae4feb005f99dba06679ceb92d48dcee909fae4c470037cdb66fb8d320347a186bb4b203c3b496222c97206c7620113a22421ba3a21ddf2d0012fc4a0580f6772007ddbe6db37d4357601fff455904d0097cedd0333ce74e2291b9ce484b480f1e88ff8c203e07d79e37e16307c4c068e0287549eaa5274e9bd5d43aba68181d527aa99e6fe34630741301a3d00adcb23f4b100f1c0f2e5919e6fde2a8af0873ba6d8c0b3b0288033e0164018f00efb4f58db926cdb32da34b49696969655a1a8e4aaa28a803928e28b19e0081dc6fe827ddb6c706ed1b53f56828ddc685bf9043b9622715a47c40cce49c52fdafeb08878087ea9d50401be010f00c78073dc3af3a7f4b4b4bfa4b4b4bfb4df61b4351c8029702939c79da1736f9bc736c32f01dbc08be00df0087809de801d3924c626254010524c6a7248d51c86aa7077bb427a3e98e8fa3774636fc221e021fa6c5d32c001e78077e003946fb926cdbe66982bfa5f2c4a5727cab30ed007de809ae2c870103b8dfd0313b8dd37bab8cdf2fd5a06672d015bb8c02093f04005fa290159f016f814fc924b5a04876924b78749307fb7854578098bd051ee7674262f4147be9cdddd3ad4013e4844900c7b00ffc6571d4ea9b6dd62b87792f25ebad8036a1f50d75b381269d3a702dbac753a65b754db0f9382c1cb6e56db786db6db6db6e3723c3e7866db8db71b6e3bb2300fbb8ddd645495b325be71a26db1d8cdbf43dad3449027b8419e07de8a48235c905df8193cbfa3f0603d3809de095092a941581488279dfbde0207be9cdddd02f7ad4013e49006780c1d807fe32b8e24b6eb15c3bc9792f5d6c01b50fa86bad9c0980455c252dbaa6d87c9c05ae0597c52d99eb6dbc36db6db6db71f4787cf0cdb71b6e36dc696300fbb8df245495b325be71a26db1d8cdbf43dad2454131e03c70a1001e3c201717970fc131e03c70a1001e38afdc0d9e40f94909a496449240b4f024060e487dcf80a1d2d4131e03c70a1001e3c20161f09cf8235c909a496449240d8e480c1c980ff77809fc9205d78cd0163850800f1c074e480c1da136e61b6c1cfe109f602d73d03c3b6838de39ce7dce88e775f36d18015e8a01b7e6f991c48e602077c9c689b6faf27d478071da96ac11df7a0447e68b9d1ce8601c3f3a392f3038bb7dcf8071c036f56e11ddd00062e0307601ff2aa449540b0ed8036046bf50fcbb016bf203c3b00dbb6dbc36db6db6db338678a6dc6db8db71c003eee360257a4af93777e8089dbc7d7df7b5a48a83e7d80b5f901e1df2499e29d36670cf14d9ba754db8685b40257a4af93610089db83ec7c032e02078143c969248eabc093edb6ab6dc6db0133b72372370064ee302dbb13f27d566922bd01b4f23fe3c04af4436bfd00f4ee0f3e3bd6050f25a492222f0947b0403f756fbba3e8fa887afa3e8f8015e027f7c0347e0103c803576fc9f08915720369e47fc78095e8f11ddc062f602df00b7dab6e80b0ed813aedbaea0effa01f7ec176e17345ce8e7473853fb4d135640857e8cf43d6d1e1c809fec8067ef013179fff8053e0fd7e92bbba4e008780e7c023ec021e03776f82b3156371291f11d2358c39369086d75b4026bb830176db540ccee38273a28027c03b5a21c9700efc604b7e83ffddeb01c3c1a496b4090f008090efe2f3d0103c06df0e7f62f11ddcca037f200afc0011f6010f010874e336ce9b8cb66f03ae7330dd72373ba36d0fd6d82df4a8cda516d0036ef14eb140da3e6dc66d9b6fae98a8dcc443ea8900aaf83c78081e14cf6dfe1f50d7f82a5c09be053f6fbaf00e3806dea1552ed594046e3ad34e9d368081dce6600723739c90925a058724f2925d3a69223478bff80853bc28cf039f01028796924b53caeb11f9060d8071dd3e20067d30247c78010bf401338401f7e900173e29d00a1c866d9b38fbb131160cbb004f8081e88803d1e5e01b7aa2167f028b9240d8ec4022762bfa2
end
section
def P8.y29 : Nat := 0x207279e73b403be68dec0ba063f739d3801c8dc690138e7967d5f8009dc2a22c8072edf4604876447f98fd8eff43a802c90718046c017e209d67c019fc409489c551b7dc93f610c72645a4b4b506ffae025749d2203379d8802e7e23a9a4901cb80a1d12325c23ce02176c0d4e5a140037e80fc6700f8005a64cbd059fcf03a79241bce589a83af82edf9b00466cc66398707476901a9d289e40f0f5ee8077f2f52685fc3f442b5e0c2f2d249347cfbfae9acf4100f1cc4e01e83af438001fe013f377941ad27a3989cc496924d36807ef0602979e6e240087b6ae0c1ad0f9d6106c61d60b1ae23cf81e404578c55862e443632644e106cc5e8b422f69b9a36b7b0094941f0600043001f877c18d6a5c2c7a00b1880b9cd2a751997228831e975bd93ebe00cf2c21e1e27ecb00094ee0171dbe834e0d32d1c419e3fd69502c9314c3d06ab680b18990c35a02ea0b8340e57de0228a40b9e3e7d7d15806dca22b4bc05be09df58c3f018ddb8d107f440a4ee302c64340764f00a7c1c9270e7679f2fa2b2f5d98057c066fca02af24b7930303f169022bd3e4f95b6b0d5e06278a2e94015ff5a1ad81009fc3b007031bb71a1f7cd12210d87151d8828008fe8bef03579e80efeeb6c21f263b06c0257e02bbbcc3980f9f9f8083e40c1ec716c4a412505eb808a1b441fb22c8d70c065f696c092492d261c8179b374e4a1ab8083f06834fe914f7f2fb83f0fac11de057f1842987af3b13a127a07d79d4b484e50e4c724d38c638e63a346e987322fbf49f4013c9128f726c3d2a927eb8d71c00c06aed34dd50107c045eada760805e2b0617e004fa28473c80edc81db5fa6413fe5ce412b9ddf610e10e35c70036100cdda02b781a8057faab0dc102edc687fc1fa1696f516ae28a033cd1083780f1df0d8f3a5dbcc080b1f9782c6202d75428345bc04500a3418f5b72d36189b317b7638013e8b86a9cba29e80efdc02e3b7c09e729018a015fa5794e0a11c83b800dded80a5f0168007f809fd808ddd34a38dd1c3de8e3774a061794655a344954fe0a187dda04b76b71a18df090027d163028ffd036f8271fed093d15b6051ffae01bd0f2760c2280d6d6d404fec046ee9a51c6e8e1ef471f774a0614fd8cab46892a90129d5ea9ff903df017fb601c78025778031bd39dcd39b26069b4a7cbee2858ec05bf018385bf92819b01038073e823eb452d1a0071c060ec451e4a496c602776b71a5680c1d8fb3d03667b774010925bc01def1caf88b3d621a8869d1b77ed36c3e5002d3b6e10fa8af1c07eec8078fe35064a209bcd166ad6f5a50038edb45683b3270163b050b8ba1c0bae6b8700af802fd80f7e823eb00bf8139eed10dea02776bf05e095703b7e0222ca980cddbe013b8026928d39c69c05e7eb3b67007fd1fa8a06e12b0b39e08381d108afc03115f85ade80ddc80d7e0222ca99ef137c8800026928d39c69c05e7eb3b67007fdf8d8bbeb20c62557dcb199929fe70e5937d7498340a8e4865485c2d20f0f6f14092f440027049e1d75c6df474925bdf5ab8a280cd8200fbd629d334049701c93c9e8adb969b3200113d0023701e7c0f2022bc62ac33f15987a238b2101cbe0512436e16b1d4655b8c052e589a077e8909a0019f6540dfe48047c015f434258901038129f90268dbd911e4d434f60e08b4380081c038ea8151da1249e89468d1a1ec51fbb36c01c7a65a946cc029f7214b87fc08cf3a84566534cad0127c1a40fd2d432a5231a32a7ee19f36db36cfeb6cdb3ea172c2080ef849fc4d40ecc0c2f04097db00ffd80fbe4017e01ef69e8e00a1ca959d9b600e3d32d4a37e9a28423c80e1f9345ba02df6d8987eb68d3940c1a605a7eb66d9d36cdb3fadb37f8d61931f5d3c17cd990dc5358541b0336f68a963cb1f4881e361ad2a05fcd100d7810ff0c0ebe405aed859d40c93342328e7d15806dea9b26cf0b30d900057e9a2dda086805fc03eed152c7960d10d34c9318998fb8c537c9407d87441cd78381e3b80317015bb7c09e717438175cd63e09407d5369502fe6281750e2fe01f768a963cb068869a6498c4cc7dc629be5304841da2dd84089438ba1c0bae6b0f4500e3d53202e0ef9b18217d14002092401ee2921120677eb3a070177c060ff5989a49205376842240b6e484499e47f83e01d21126758e01df9eb0001bf0eb8adcbb3b8e1a02f768d28d5f0b1f80bfc01ff3e0a6c3dffa02fd1c5685f622ea406af399501ebc4a514a287e50fc34036ed38032edf7568121c04cc82f03c14bc0023eca94c12fd257ec0ad0117c000e3b7d4120845826e0e8402f7600af9c611dda33f29f27d1a023f804fe6006aee0171dbe04f4209011bc690749a3c380bbf006eeda3300fbcc7dc10d0103a5ec40a046f00afd4fe59900089e8011b80f3e040ace480b9dc6df474930efad5c5140679a3ccbc40d0fe44f0080eea8093cac88e87cf40077e6a9600f1dc02e3b7d00463a7d7c019fcb4fe3a0650e028f008244004e04b780c3c5195f2afee5a5a40b4e04e7c536a030f2828fa7d77c7a458844aad34e31249011397c94046e034700db9ff3cd1450087902e7c2003ffca8780cbc083e0ea7e74e9ce602f77481f745a83fd14038f54d95345bb410d01dfc6c172ec449c5044fa095f4c9ec6027f9db50277b480fdc9206c724060ed057f0fc10207a60fe13b7007fe23603cf2200abc042ed6c204924925ad01fb80f1d067ffc
end
section
def P8.y2a : Nat := 0x2fe33601c788aab9d008fa2e3b0c9ee19ea21f89cc1a4046e624db3659b7e4206ed2e221b2c24c8ac53abb86c8386c882af93229f56774032ea93d54abbde3603278d80d1d070fc40bfef154578411c2b655b2114fe0b8621ef3807be0b0f271496227347047b8125cc6d9b563602876e46d7b7f0002fea73f0587938a4b113403d0058187e013f98294e754fd5ae03b1e89bfe01cb808fde1281c7f96280f1d14a9eeec8f00e7ce803be0a0766d87e579ebb602276013f8181c071f08c01bf0567d60285d6758e0257fcf40546a39a74cd090044e00d19a19f3cf70103803bfc04d700551b8c021e0aaf680c1cb11a37ff8072e01ff6784a012f01a380adf962c31514093f248342f6c263f8a7d67aaa0308bf8106027cb4969a40fe87ce95a6d806fe04afa602572a30430f3c075680922a8645fc500bdc07714fcb72c10178217c3bda212780a14547602dfba180ddc1e3f40dff7d028e92643013fbe602d7202d786221086068f834e9fd012bd32009f9d07641d21e543c179fe05bf09aa424d492c1db80e5e78ae014fb2a012f005ff53dc000af805c7668ab50aa401f7c11205d4407006fae10793dfa9b102b83668670d163c43fc18a17a04bf11280b5e033040085fe388f6ec480a4edce2b22b1ab886c8a0ff0b1d09f8263f3bc77731e3cc86cba00a3ef0d00aff5f8de2825e00bfc7131dbb00b920af85f40147de1a015feb0300808cfd4e202a084f242249804d01d3808ddb360506c14f87c0c020233f5680507684d9e038037e034f04d39622a4b2a6ba61b5013082d92c0ed01f687109d90043dcee2f50097a33d0172e7bd674ee4035f765e00dbc4178263a80a1c06aed9b0283b426ceb82001ca67621a150cd107e0fe767b42248b2007fe1717b94085e0e1fbc0087fae390179f950099f51ac73694d44121a857cd56c8ac0305b02178165aa9dc702394b0d7dc7d0e3e674567f08a8ae8228083a0d90e3880bcfca804cea23587aa01c7660267549eaa55def1b0193c6785dd1600ff73a0197c7618071f0cf510c8ac4ec073aef33641c36442b998ba48c7d0ec8470077dfc9bb9ce10db60267739c7e73fe1928b110065c0c6f4a9ae63449e0da10d7dc7d0ec8470077c023ecc03d01e0e1d90f8b8b658401f08a8ae8228087ef0021feb8efe02f50d811fc82d3c03be67e6e038f90017f420e489f9c130ee980a1f9b018bb300c3c2702cd1c076ec2a2ec19401c75e4040ed801a3807fc037efaf615a00e3900fb9230888190bc1f2bf3281c02de157e0ff0f601af01fad501cf9b0b0bd003ef1c6c0fc6bd0faad91583092314948190bc1f2bf023de303dd8025f3ae801df6aac065e41a4e6857fafaf9f8eb41cae040fa3a03cf7800e7d3513600fe031c0b9b764032e4e26292e23118bbc01e38ea5f82ea02772584eef11f731e3ce61b2f7e3a6f880008fb9dfb463b001b7988ad5da7d199d80ea1890ea90935245b201d3dd032bb9ceb9148dce6c4e26493dce2addf554a0071dfd8409680b9c7059dbfeaae1747038062686181c0a04cf4acf005df02f380f163f924052f42507063bc6d907bcd90e81600eb8e61b2c39ce181313121de38a20f43a0403b7d75b2a4060e4c0b49246a6fd4784ef804c13e0b19fd051187e04e2a1dfcf0273c6a6ab46904c3f71e42b2a91c13aa856b2c0898a4e1c040fcdf201138cfddac4d646bb488053e0321b2e70ddc3e263a940b6ed9f465b2a55014392d2d24fe0d5e71bdcc47106361b21f2e91bfbfca5c1f41ed02d178db036bf360457832b7021381e1c6c2e088741c3f20103a2e9bd87ce2d146db6a56cdf2b4e2083600057f3ed223b38b65833b9c4d8646c05ced1b01a302a917b40d8e291c181bfe1d0f011b82e9c6593228f26c8a6d54aca961580017edd34ad95800ff73b75b84b1c494bf9013b926363e5342bd0731a36fbd3601b765b3004e084582b09aa1d00cbe3b001b7988ad00e8cd39d779298202c87466f8808c18f2b4a76ef06f85286a60e8803fc6013070ee93c930d9615f355b22b0002fe337c404007fb9d00cbd03c307788f0c54b0eec204ac1e324c365843bc0aee07876b4b4b4b5ad2d2d20237318b6cd966d9b66e9940affc4310fe0178e1e6363e5460f0058d69c078e7a15079c47a278fc02b13b03f884d30c460f6b601987e1e9c031f01ef924072ed24b46b40623c0284235b71b6c3e4f42409f72d28ba274379fea0aaf2030725a492d24e4aed25b12696b610697fccd0d7c9203976925a35a0311e014211adb8db61f27a1204fb96944d307a4ee2ad2aa4141d1d08e11682ce014396d09752296f05cfb31bbd8bf5f320023e00cfaf0da12ea41fceec4f6280f7c9203976925a35a0311e014211adb8db61f27a1204ffc3f70f9a586f641407bf9b2e8cf401c94096811dd9b259b6966c7e2770b29c95f82eac5a7788cb1e20bd606d6170036ec28bda7c06ef414fa335c178050d308b5bdcb4a269834b5b08349fc030510201dbebad94e9c21f30163b7c4044495220b364a802873f7a007de3908eb1b3b8f99df25e0ba8151d80cef11fe1e20f84d16afc6d0b43e9249249507c28fe0a5769ead6b2cfe17643c61d80f584ed9d9013fc023eff86f71de3b05ef31e2db003bd5100c3d00a8684006096290872137071bb20b0f0e28fe0a5724908b5a05a72ab12fe168408b08ac28b1e2041e4a8145eaed2bf5c1fc
end
section
def P8.y2c : Nat := 0x907844c8681e0c8a106a18f5a49302506030e292406a316be1e64049c529fc3b3c1d4e03c79f57d982ed1aa2ae8b73fdb8027d1480297e44c420e0a877cca0150582661dd6038677a83dc019e07c9e7db0713bc828dc078ed56080cf450097e6c6e71fd3015628a01ad4e08167c043e0fd7012780ebd3c5c298c781e3b0848787205672405ce284300ebde7dc7ee2a10481a45402ebb0adb0d91361b71261fc07d4e080cbc040e00ef694857e1e38f902b39202e771b7d01e3b4c1cc9bddddcb54aa79cc088374c54b3a81f26c36387246c39114c0081c0369200fb0ccea0f4ac105a21c9c116ac9aae3e8843d07cf5c0046e04ef248a086e807cf40c75b8a5b40207ae5ee3cad29d07e5a417cd11d6ab8a40979a20277019780b029abf008dc09de209123f805d76062701039a805ffb8808dd3daef89821d978081c01ded0c2d1038159c90173b8dbe8e9261df5ab8a280cf3444639c6796a133e012f024bb805c76f813ce9f578f80db45fc250388aed65427addb062bf5e7092c487476404ff2403de03a7e03ff96220307345eff8dae1f7c1a1125d3a610eb7c3bc9b411921083bcaa8015e009f75194ea46ef8701fe864fc24285a3a7d185d1c6a6ae2ebe4da6d86cdb32022bb59509eb76c184ee05c47712588fcac6178599f0c2aded2484810fd4a202048015e009f7502d13a8801d88a581f15a00ff4327ca013fe9b37236057faacbf9b00b1e864f6ee15317d6e3431be0027e8b4d9f4959cf458e6238ac8480e2876004570e62859d830de505a21cf68026bb8a8065c046ec9a817094309fb3e9d5a02c185a08743708212370183c20a7a1d43cec05ff4108038f913243704e865fa208bfb872b5d464cb4d025780e269670651491faa1e4308583f519005fc095e0389a5887d7c8909a823e2fa6a1bbcd124b4324f405f486bd3680c1e2029a1e5780e2fb887d7c8909a8248121c062e9ed7602ffa08401c7f01ffa90173ce010b824dd5f8ec9a05776e3431be0027e68845fdf25e5698035f03f0c303801c770a270a31fdfa96bfae82ce71cc4e4a03f78052d8a45aaac214c75b92004f9a2d99815e0f80fde3320183812dd562ec9a05776c6a66ee4c2cea44ca011f01138e1ab479b7ff36fff22c72b01a0488e88dd243ab701a3c0102038b73b9f108970edbba00ca388703c90e5ad8005ca1e443a6fd017e8b4094e1c45e7ff2d44ad041ba7c4930e6cba85e7680dfe0e48407900f1d8a768281bd0f00056e1d3c920647e03bb9626a0b3e88431c0bde014f0237f734925adb7199f634c302df00e38037c06eeda532712ea0b31c941a53c76253618404377ce37ca740b407093b0c772d00e03ce30f63cd63e2841d7aba9cdf2068e2c5973411ee013f024fb8c07ee01c76a05861ddb3c5f81c5c097e0607a4d7d710683a6b71a18de5009ff74218e02cf540a6e0327eeead016bf10183b409ce703bf03038065ca268404b78e374702c2044e608090ed093fced8309dc0b9bc4967e1cba39bc496261c70c0fa698201f390183a7d9db060b0dd21d261df5ab8a280cf344218e016f3d54055e01af289a14ee015bce71c6671c46f3f1dec3920f400a1c84e278033f969b3200113d0023701e7c0f200dbb591202176b71fa330e5af0824a26d102e780bdba585fffd4bf0036fca06c1218a2b4ffce019f3479280adc068f000936c294ae515fccda5126f8036e045701f380c5d919d151e4a04df00fec01c327e64fc63e051e31d0ab006780f1dc00e0d05909eb224c00cbb5be4a03c7fad2a05fcd18c0dbee3530b9c34a5ff644d86b7041b80c5d389e023fa6cc80044f450434079f03ca48b0c038f0841240e008a885b002b064f2501053fca7f94ff3c8036ed6449801976b7c94078ff5a540bf9a29409be00ff9d621a00ba0860c33b3e8fe106861c21049be00db81d5e8014390970c43013e68a5026f80006f80f1dc2e5d3274d7f5d059ce3989c95ad800e5c060e01b7ead558bb26815ddb8d0c6f8487e1f06e8c55489942c2c7eace9f9c7eb207e7a6c8b5389e023d62449493cf99c8067e8f0173c023f0004de023770038cc0f3e079006ddac8930032ed6f9280f1feb4a817f34595ae08128185fa3347ad07e06ff024fb8c036f084126f888012df1686ea42713c80036f4d9900089e8a08687e2e8a8a00ff83422493cb28b4f52c405a7eb3a08420a0e05772c9d36791f20781211202378cdc1d268f0e02ef859bf94019e039fe449c72ac00bdc9788c9342df8a7c9f4484480a5e844591ea95ba2ab49011bb84701a9c908933aa700efd105e9f887690a87d5b39a7e400ffa21480d01cbb69401f797682b405efc4532a05b76d3f9179cd3f2007fd1095780edc2e549d326cdae9d3a6917cdb721649e225e029203f8217f0ba03b708042ec046ed9b5d3a74d22f9b6e42c93c44bc0524050ed215003f87798d7f13cefab53899408187061f700b1c8ae50ffb240c0e862a0540b3e03f7ea0607a4d7c0eafd480cff0134a4f456404c754094ee05e5201973d7e3e06474930efad5c5140679a29482019be7710213b689aa4edf00c9da0287805427d7c019fcb4d9900089e8011b80f3e040ace480b9dc6dffc12035f8088b2203376fa3a604277f581c9fab6754e01dfba080067ee0101c038fc
end
section
def P8.y2 : Nat := 0x167f13cdf1c46321b7d2768119f576140c17805cb76153cdfc64774200457e38b00fb7c4e80fc8ec0f025bb1400baee341ce88bd01e67804171c50a1cc92ff20160081ee8081c864c62cccdcb80f58b019f9d6b7a6a00dfa7d1d25211adece97c758162b66ae915d5a71771e9bc6ddd8db02e3b8d080f31f881dbe5a127ed40103f469ecc772554b7d6b36786413bc3d04bfa841a9037d4fa772adb3780025eab4521a4005542dd6339c8140a8fd694e6ee9f008dd54a1707f8004fdad16cdc005f8e8063c8400cfa01a7f5857d9d1c4a9ad225b6c1750a3fc4e067c2740327e98e87b1bba05ea2c01c7fad804af4c934025739eb8eedf9a29d0d421d23c3cbcf714d0e1a00b6770e67411e9927151b5f4044bd10211d840327a0ee49b774e8ea74e2644686ff48021f6b5f9d001ce90393a01f3c7004ce4900fa44d307f47403c7c0d02302ab0e2ee6f05f87045b8219d8a1910c2c3ac06631a985f416eedabb46483100ffbc9be26ec013fabd0690ee29b4119272c7e58fc0bf80219f62cb8ef97ab442f9ed107d79601c76fa9a3a562089839aaf061108700affaf89b4da6aea50870042e86846a0ec625d34064fdcae63a89c69b7a038c48bf5308e3c0ff5e5821b881fa0c3a7e8ec0a6b1077c075e41403bf603e701839271496c0105a819b5768dd4a10c046f82fc3822dc19cf8ac457b0e63fc12ba3bd677ff44200e5fde4df1376009fd5e83a00af631a985f40c8f19f00addc7e1761b802bf6b181bf0fcc7042162086ca38088427f87f9037d58a56500373c2d80f2a18f2719fa7d928001ef5133f859bb8e368c5718fe6f10cdf2b53b89027bf545c7a50ccf9fafebe209ef46cba25f4be4d825b0f201662294c61ffdec940006ff26545b73b7acd10104e3d1d2b002fe02370067ce807bfaba0988e2ac70a47857fc092e7e8065c044f8bc44739a58e73271280bddc6021724ff23f838f1a7085b68737a16cdf61c9dd1fd6c48a360f3a009f631a300e5d9f4861b739cdce0d828015f6b7470c0c3c17b1d2b3041432b8bcea7481184925bd1dd834c72b8a698e8c92f4edad361a53934b4d5dc51d677ff459adeb68fcca60e7db46004f9037d58a563363b86c021ed0019f8131ecc7464de259b3c00a5c924040fd5175e23bf8dbbb1b605c771a101d15ac0007f9c421e0850113c7308c3e990047da5eb671a30969fe1c809fe5a7e34060c064e18df24f8f839c7c58750902a0870617e98e803a63a00b5cfd34e45803ba7c028c570d2fd16c8e9df5b013fb690fb4800afc0c01be4927ebe8f8040f31cae0898e0103a5e229b0f89a5a604169ff880a1d003fc81b5019d00950219838efbaca8c4d00b79120b0b92c4430e9c0f4207010309e58019f8908205dbb930db8966f9812cd71e340173c6803272405cea93f7346f70721034ddc986dc4b366db37dc49533ba407b7019436a1e01de8a285403de49a5645e4e7027480f6e0347203c78c403872405cea2854ff7174cd9b6cdf105d053267470796e67a4c288403f766eb4acc210805cdf384260d6dc0403925afe920c27ae22d2593671cf0044f28c7a1c04fc307cc3abace8fb5d113e60207e739f7d60133f33f6c60f50bdb4993f4076fe00a878c86c602d711c3b20483fdee6a87fa0e11d4cb473a9ba0a01cfb5216b96c59fd6852c2111d1e54f19885b5e370004fd804ffcf138037e010f6eaa0d9eb4a0d8c05ae23876408678ac98eee7d4bfb2aeb3a00444f9b29ce73e2230099f99ffe1512fb52162a936cc88d264442a13fee66cb5d16852c2111d1fa140add33c251b32dd54dd33605582c021edd500e4a1a143a922758f7dbce549c71a87113b2a2bb58323c962248f700e12dc0a2ed8c86c6c782944e74e984a3c429e1ded017ec3bf7011ba262ea095a884026004f9af509c02d20b1a50817c1ee73ec554fe8f1b811489cb01f80889f0638683ce8e922033b807de2b263bb9f52fecba1701b66cd4037f1549a584d5fa03b76016c0ee8b4a696059f5d1fb0f646df48c5b3c25dcd9e7c9374cd3719aa1fdccc305ac3a158416f9bf1bd86b2f16b9d1b736db4ec08b6835fe80edfc0150f190146f0e8fb6ac6f1ce7301c3c8c092ef9d038e38e38d052fc16e162a3fcb54a5ae035e58f99ba71892d29b1a6e92715e27e9e4eb2b556a8253c699fc3edaa214729ac105a878a77fd38c49694d8d374938af13f4f26416946e3414bc6f61acbc5aea362dab05ed37d82769806ea80003fe589722b78e73980e1e4604977ce8150303554a809347e80edfc0150f190146f3817c870d2cdb36cd9a2c3fe5ae035e58f99b66e3125a538d9a6e98b8af12cc9a6b91b684d3a69fac96d9fcac3cbda6fb04e415261c3b0d65e2d7518c0a203d80874977ce81c71c71c383f592db21a59b66d9b35006f9552a024d6af00543c640c89e378e73980e1e460fc1870fd500008fdae035e58f99b66e3125a538d9a6e98b95dc4b3269ae46da1c08cc1dce6fc070fa8d8d52adf13185839fbd78b5803fc0bae02df6431eb080bbc4440748fd3ddc83472cdf1cd3e807dcf12a21da0487ec58b840d914db2574130077c54d7963e27002272de6db59f7321c21c624dde26f1337f84b01fb5a30415503a940f0f5780dbc105e7a827796b20b093f7d141a6d8166e4f2b442854eb62c066e491cab16b60d9006b83b900710bf7725c5e3f73c0bd54ce459b2d6b36407cfd31c046f0177b3249a74d2b64038ea955fbf35941a02d7e0fc6c50f4002241c5dc21ca3c3ba013ff0d495b01cb9b120438157c0d78e34d8779480cb4318fd6cd90203b98ea1a10008780bbf9335f5b2299140afa78340a2fc3a825fc874cba21e36fa6a40da9d3a0129106f43ca8269b4001be89b900a1da149412715a029708032f12a357c3d5e036f04c7a09dc07e1268be904080cf92492490613c09a8037e80df00a78e91e61dc0009fe9b6018fdd03d7f1392824e2b4052f4b33f460fda8073ddad168037d98017f09543ee78064253fdd036fc7004fe009f7200dde380377a580848170e078764d680c1cfe5f7a45300b93429b21c017bac71cc1f303e801c76d26d9fa7e89d00c7b51e803dfbaa80e7d806dc94a326221c07916b6fa31c90502274a6fa13080547ea8c7f0c978065cba70046e5a4c0b52894694050b128fc036edb7d39b6d571a009ddb6cfdaf08ee00ed689203a76c02017bf584089d89cfc5411e0a0828e1edda53442aa5f8060d011ec5b2b57610da74e98078673686316622286c20fddb5c0025f66eb4acd12fa347311ceec470986db6416b6fa336e86dd13eb6cfedf44e804fe9af55b5b009f8037cd300d00bff894a2ea10e9c71b0ae9fd8436ac71c6d8071d9f1d830046ec241e11dfba901add93a70340a08741da01d3f52f7383a5da86a1828155a07c025d8089db35efb24074f12849d009780bdfac2044ec4e625a4b489cdd37d098fc470cd68b8439156c0e4ec6346ba072702dbb7904d28d1952ae03ff05e7b1b80251a31841386e5244084701db8525b02d2d0a0dc5600e3c444fdeec839002bdf874c1ec214ee10e455b00e3c689420097c01de6346bbf409aed25a475c019bb80e8cad52b086d5da00169808df05e77273b81a1db6d809ddb6829f80d00e7905bf113c3997a861620b90023400e3c9d6bb5bb8001de4d36bfbf55bb4d31dd58a7b839ba3e9872006dd9c98e8853f4b925a21c5f06cba12bc070f0833b6841adeaadfc080033f0d6882f3c9816a5bbe8088fb0243815dc9eb931d12ee21c8c47770ec7fc23017bcd57248db39a28dbee7d1f3602778db8de1c6d2b63468900c1f982022ca38f737438121c0cf10cf93a6500baa305d5e8e404ffe9411280010f806e724b470044f4e9f2758a7ff3f9b8067f8a6a1d282248a76eaa018f011b85092cdb223e7c9c21b7ce1279c247f03452b57029b81e1f181a0077e1c0eae09c76286240785475d75b730dba0b92f25e4a7ab87f1f80036fda83e3fa9fde4df771bb004fead2b74015ec63536bfbf689fadcc5f81a2b5d09b5768dd4a258a70976286280f1c56ae053703c3eb04545a248a76eab7401de63536bfbf7a13f5b988ebaeb930dba00dbdd9d6a71128071d10e51cc04c18185fa007dfa63a00f9daa80704538121f9adead602c7e010bf7725c5e3fc3b75f873f786280f1c610f1b40b0f1dd6db6026770072ee1fbbe07535a308e944023b9f9c000bfe269b5fdfbc01b798e66bbd31c0207bb388a6569d41b5768dd3da0038ff92e1817a6d1ab926fbb8dd8cdf139d005fc05f0ba785c18eef98081f9a0697e00dbb8d571aac05eee33f6fc0b59d38c50053e13f18853a6230183911f3654924090ac039e416b3500a7ced4ee8fa511a329dbaa802bc2fd44e86db492f774c746db0efe15c1131c0207bb39994d8747108696d385d87827c563ba76db602676db415bb47e0b7ed2a35bd55b4b76337c4e76edae00057e0600cf669d36b7a3a0057804fe63fe7070113b009fdd1004f8171d8133c2e4e623801c98722287508088e03479ce387e2e0e02dfead25a3802d767200b5cb47006ee0387eaa7970183f4191080d8ee04283e0bf74a18b064d2d64480f1cff1e02e7842fdd1004fce8033c080e00bf80fc
end
section
def P8.y5 : Nat := 0x55bc079e011fa06948305d8069efe4f011bb0097c08df149f97e121009dc15aed86c01b32d84f6ed01e3908072ed2d2d69ea05e7445a4924924b7e751c02cd2d60c9c03d79d89d0fe61083f15c041f0c8bc040fc02800d5cb011b983014bbf05c046e013fb0c938047e35b21009dc15aed86c01b32d84f6e480f1c8404578421a09fe509574677f0b45fae0c178dab1b83138077ec121fa0a3ce023de0bc768e806dc9810333ba7ff3e0967602f3b804c07cfcfbf70097d102dfc563ed80408079ce37f3ec1452ba6adab70280e582f09fe440c025f1600067ce036dfd5a3a01b72604044f403372484c9faffc9547f04875d41d19e870ab988d5c746be227625336793e52699aa07401f7a01bcea7d7f0af8997e2bc07f038005e4083f41cc04df8447b00896c9a0d5d28f94c9fad56cdbf8416ced2d26b01b406f8037f01c17a425494c6afaa8047da060006fb4c6a0a4dff84782c015fc8505f45d00f5f1c583963b1c1c04aaa0ce0b5fdfc1bae178ec466cc0e013337f2a41401972326780737e56ce84f201c1e1ec414be2edad1918013f80b59130002dec7e4dbec4b20fdba3da201fde12ef058bc19042ba70783b00fbb3012bf36c7d78d499595d0d42dda6d9134adee37625d3b9a7739c93644d86ce762737232d8806934e98065ff8ae232670273f3012410883944968e331ceee694dcc39cda538c5b0ea7331ca0a217e9b667141450fed6030282692cbac028402eaf2eefd10530ca83826386155fc6e79681ac6090c51a4326982036982f556fba3a4b4db60aab00878057dcc0b00f11e012ddc0113ce6db4b004eedb67ed78de8814d1e64b9c5a4d3a65aab66db9fe05d5b2dc3758e6d46d9b24596edb71b6e809b91b88809cfcf88f2b7c4fcb78d4b9916bf05fc7b229249b0d9c71ba736ce01ab674c823c0bb135d1ce74e9a38977f3949db71b6d83a7c2f04bbd1010fc023f41631ee975958dc8d8099e497e2478bd0f0b80f1418507d16280ade9d2518f7475869c525f9a3008704f934f2b6a8ebf6469240e3ab6dfd2035b007dc90363945d75f95ec8c01df3a08d724b4e29203072410be010f2fe8f87f139874db69507fe307cf83fbc052e905023f8053cb491c416339ce6026768dd480eddfd2d3cada5fe09e0b003f72cab0cab234277168bf1bfd7cf0007ddb1d02ebf17f0e73b92e8c4f55d9dccdf39ce322738560d3a74eaee1b8975334c49078ff85a21de9dce851b500afbef9d96d5b2045667247020392393b6afa9d252e827dc02c7f9361d12e71696d382ad9f85d63e0e5e01b7c223c4e380013ef88b1db0f615c1d9e35ade06566b44068edb603179c0ec76db092d0107b7c25de09f77ca2c3cdf63fce23406ea0e8cf43204726f02878d00e7905ae1180013efa353a0a574d5b56e1802bfa84aba33a243afc54015f82f68a7f5924831f14c72b855cc70081f067332fe7b92b46be227625336793e5269d0b12ae8ce890eba82c07a01e93cf05ed708c0009f7d1a9d01814b4398b585a74e880fbd8073e119d36cf95047311c00e46e7392eb92eb802177cac8fe32f1746ae3fc660f23988e7160991329bf5b01b8601bf3813817540e803ef42d6dd06aede65006fdac0c5ae36435389961e25372536d594e46b7089d894cd9e4f95f13349f82a0d9afd6015f696daa0071dd4aee3ddce720a3eb142feec01f2602ebb140c0e29fb7eaf4013e019dd16f734cd3a7401b7963ce2770e46b701c711ccfe1e55d43f917d2d8c341df6edc8dc4404e78143c6a5515e03e186d9e12d31411807e9860c5790ec4eee71f1a95d156c3673999cdb32e0f063da3b29e0bdaf138b5aae92975fc760500c803c64f2e24f4277337ce3e8c8805376db0113924440e09f76e51687961ee745a3269cca0d88994a346bea7494ba09f61068222c83fb0d800a1c1e065da4d3a602071d7444e71e1edd009fd912105e50243b0b4047259169011a48fea1e1011a203b271c143e8019e010f6d1696b2242a3f81701f91d41c01bf8a0f499395701c7db1807de01c76807fe8c5d8ea25745e57b425e24c30dee4a49e900015ed0c1ad009a5cc4506f8fa3ad1de892b038ae40f5fc0286a7f95c3a8e2549b6dd0f936dc6dde14407df041b744de700a1759645b03a17e16a071250eefd6e320a88f5a2ce1e4124cbfd6e00adf92f46e369f8ef828006fe2d608af6d115f41a203501f78077f1476eb6cc2806de9835909175ab428d636450387839f6414a62d174979bbb1b6e332ec712b21b6da4e0605422da5e4c426414f0e10014d261ff5b802b7e4bd1b8da45d25ec10e2440280037cd6139b20adb3b5bdbb8c60f7181583838ddb7cdb31f38163c09f8265ae2d47f28092ef91c4880e6e08620222a5d41c9b8707e8faad9ab402be154ba52c2a00d04f48348359f265a4e9aa934966d9b6a2530741cfd000dfc5adb140227a4ae607f80e31db317f8032c0e6008dc1dc8979b9192db9cd3a332e48d20d86dd34d052f1b8115959718b5e2880025ee8a575d18aad9ab58023f47175c49a675d3f0b383ffc3880b7e006fa29c638013f6c032f681b7e383a485720095dc8e3988efce430f8177c056ee4c36630010bf725ee894a2f8ec61f943100d259b3577119d43d2ea6fe2c34892525d6dce69d1a8644d87239d89ca890a0ecda332000cfd50413b064a1e981db37dc49497f84b7f8027e095f668155e3944ede988936c2a78392dfec017f3ec07c6c056edd4a0a9e3696045e4b11c96b6c0c64651a87015fc0c51c9550e63df042e38201acdf39ce12cda74d9b66eaee3183dc6071af2308f039b738c5d2bf8689a069c2ba013fb7cb24fcbbe0fdd811a7e1d2ae27eb3ae3de64c3d89d3b3bdce4555602bcc38047d80a0f207dc49a0fbb601ffe28e0bd83a294f6c6d1dea09fc0356339b7c43367f07c05b8121f9a42800e5f9e4b600cbb4926aee233a87a5d4a876019209f2db10ac53269d5dc3689725c5e3ff7d1418d38005be42b54a0057f8a5d68a72c20143093ce1e116882e404ee036f8041f602d784009cf009ab14c938a4d027e5c1aee08b7b63c843949ef748190fcd20637e010bf39ce8c5e67ed7800ef45ba5c6268bf8d86d76241ac0f2a7952a7bc01f72088035e4e35b83301b7ba7400ef680b7e993afb025a403ee070f015f97411753cffe3ef41d14a43f1524380a7b516104f963fc3dd36012b81042a87846b758023f424a9e54a9ef007dc8274b9281b0daea422217e3eb820e1e1c04ae1006debad09d3707db9080deee0eb40d385670e3078152fe490896f28361b734c12021c11c21eb85a65da0567026380c1e0618a800f448ad6824dfa8409c013e01af9e6fc013f648d8be830709a1cc230ebad0ace72412867f144eed1ac0381501085cf0700cfb3002be7401be492492416ced2d26a00dfa037dd3250b4d807411ae43db0ebe087a1b6e4221983e4a04d70c1068713ba3adfd3f978564a82db1a35206f9b76337c4e74017fe0930bb00fbb8f1600397e00dbf7777107178fe0e4100986c70e93d1f36de8f0436ba24b0089d10095c039e01bfeabfc0e580f61d1c421a5b4eaea51da3b43e280f1c6fef118a41f816b80015f818037cd3a6d6d100e7c098e57044c70081eeef066e491d00a00397e4b97bb92e2f1fbfe4038e73f786280f1c610f1b40b0f1dd5e449a005ff134dadfbc01b798e66bbd648e1557af602a39186b0004fc3933b6d80e1db6cfdeed00e7d10833b68d5d00cff0c39cda18c59889d88cd95abb08688baa0ebe8c1899dc01cbb87eef80028fa2db4800bf006f9a601a017f56ad700097d9bad2b345f9be81e22995a7506c28ddebf8eb3c2f80c22c87d68b724800bf02c3d00b7fa832968ad0c01b76dbe9cdb6ab8d004eedb67ed78417b09042a7401b763b443553afca8111e059a30e83ceec4673fc
end
section
def P8.y6 : Nat := 0xf8060707c05ce03272e78cf6a0197a2e9b60cf70a10805084282ac5fd17c4e9ae281608978f80818664be79830100027d28cad0f3344008afc71601f6f89d00cfe279ae8062f03c3c3161d42a237c0ece05478169306b5a605bcb067933c4bf0f6013bddf916e1fde30311359ffbe02b7b87d60d976fea66218b3b015f826202a30f7f4035e01df6027bbe5681cffa9004bd9595168a4072e49ac3885f83d3213519be14353ce1b2039360112610248529c6eecb3afeca200dfc421be028fa74e04ed0c874556c019fc021f54955ac4044e7e542075d2fd5c602678028702239545950e6d77c5e0363859261834caa6736e854c20b83fa3e8fa3e6924f50b15331d1a3538caf3746df4c546010a0ea73a414473eba6fba12ab73a446012f7470095d8b3929ac779cda3fed6d60047e88b1f703a9b1c0f3e8a140b807e800a034df222c629571a318caf374eee67071c6f00cb852cc03ef0d33683e8a1b45439127a06e8e083ee5f0872184f8af03cfa299c80de57c393bbbbbbba162e0872973700aac718d8d6ff774b6514c8042963e98121faa30bc43dcf28b83cc3561c8d9025e0bd70ce75a02efea951095724da34ba36af746a67918c1a5f73b7ade4d2e9cc220839d301d3f54683abafa03190b00edc076f42587558693a7f592ea99754db6890e960e03fe0367cbd1ce0715941c99f87d3f179020dd047e3b6a401bdc39043e61707fb8109f11a32f87a00c0e1ed1b36d9f4c336610201f2d093adc05029fa55d555d76455a35d195c7b6a013fa2dcedeb79363d283298bf006dc956a3f245374014c0f88e8d707124abcd1d7735034955a8049a13b4fce826ed2c035e584106cf36cdb91d60a11785b91b988529874fe8b65a0d8211e39409505203adf006dc92f4385adc2c5e1f4fc5e402e702aba08e814103ddd00613d8b6389255e68ebb12a4c394c8602fc052e59807c517401e62c5ab197fbdd3eba62036d476006109f8eaec4a6c36249800b5feb6c895363a47e11fbc3cb36ca63bab044c1c3578b3e5eb61430926c1f483e9bae9a614aa2d8019349d8926002d7fadb2254d8e91ff007fb85be0b7570863766fa6eba6c038f002df7ad90006de59b64f890e6c502d6014f20248502404cff5d3e4e07933fbbb28073c029f66b232143804f8167c0ebfd6004e7620988fe6f19806be153f07f7a409576e6639873009df3650862b37f5d32147136c1fffd49a00df74d96046f7c4c066da0b40ae4e248149d951ee04b7e2021b850425790604ad630087da904108ec503fff0c10391fe0605a700b19a08d8f6a74e72ae9f105203c2f70f0bb173a1c604a740078edeaa010fa2e9ddf5b929c68c497d0e3b11b3715c77777705abb4ea001aea8b1c0acfc404b701f9a461cf645746cd11c04e73111cac58ef48018c43927ca3d702b3811dd810cee342578ea28047e8e0abdfac9ef470275e1d885b0ef49555116e9a4b9ccdb8e7734a9260c0e34624be8eb1d895261c9ddddddc3be8e941e37a6b7bc4db6b956ebed5d008fe001ddf05e43e249800b5feb6c899c5f803fed321cd8f1d5088cd5fb7b466d944086e1d400e8c3a489d5e2f0601afc2013dee90de02779adeb6983e904e22c038f068380a10fb87d74d9683600ff02ff8ec7311c66fae46e9c8c496a6d9b723ac608724f4ad15a60487ea8b6f2028567c0a0f8030b8135d92133f9371ed68dca2d8021e02bf6f56b5b4eb14c2b692e8ba7586d3a6630203e8e7061af07fae9f2703c99fddd94039e014fb687e10e70a05ac029e4049c52898121faa2dbc2e5e0507c0185c09ae86af1d00cbdee196153f07f7a4095768023f82401db45d14519c03b0af00027c9741832e879caba615b2ad1480117b7ab5ad6466d0f1d5d894d86c4930016bfd6d91338bf007fda8065e8b7934b7883e3cbbc9cdb2861779783e904e22c038f002df7ad542f60ec5a1f93abbf69b496871f605d14bb82a025d0bdc3e7cd00e3f401d791ca032a83a96500a830fa74e9a8f5c90018dc280dfdf2f5d81605a61d42875600e3c406be1a93e18057b019b80f1c2a38011b9270cdfd74cb36e6406ec3b976d9badf880b6f008c314ff2f812b58d8019f6a410117c6858ce83da077319cdc9872713ddcd021b8b29d80a5db6963afad809de3035bc8d1c002076db5f5b67c4cd5a015fba03c74ae77516e66da761a529c91a346cdd3fc9790e02d7a2e78cf658fc084e0bc77560898e0103e1c0ac07001b7b466208990efbe0035fbd6d001be00afe2201f700b7dec01206141cb9ed9e6d4373a0a7f24924f36f9b723ac33930e48e9eb0ea459bc078e301931835e16e2c3a98006c506d28f31f474d00e3c68d12812d8d0fdeec80033f0025f0ddfac01c30ee33f7b904000f7d107d7848a017bc025e4908044e917f4038fc447ddf218eeac1139f70081db95ec4a6c3454003272d3fee881d2f8ac03876013bb8c077e08d8790006ded1205920f4756818f4090f180edda01bf951bd6d29a8848d0403ef3ae17b1983da2c5cf2841e643feba2672f2754e449af85d3c021e03831e0729d368151c96921169c13a4c096c0924a0a3f8303c17b1d00f5d15806ea1f6e69c233f4fb002fc03deca8b0cff91e21a9dc4813dfaa2b7e80d2f96fd7dc4a5c4746458e897d2f9121419b747ab6c03f21c906dfa5da0b31c0207a04226046e0c8a24dc805574097c0006ff2a2dcedeb34404138f47283b64cf7eb74b4c00087b48e223802399070318dcff1b9ff382f4010bb887bf8000dfe5469d3a0217c0aa1bf58d7d602721dbf00bf8130904bd7e6ea00af378866fa5391b7aa5cfb5bd6d19d4e904ec13b82f7a958017f0b75a0033e7403dfd42ee976b1d39cfe2878b060cfd960c88401b771c71c7180c9cc8a04bf8c070ee33fbf804bc01bf45d1811e03d3aa72474e9d3572bb5f00adc28121c078c25fe545a7b8303c17b1d50da5093bc910a047f25a6aeb5d32d1a3468937cdd3ac7e710cdf4a7239dc4813dfaa861c0e6e0257013bf111c01d28912b9448869f8000fe09987ba80830d0e8cea74827609dc17bd4ac00bf85bad0019f3a01efea1774bb58f98def5b006eeda3300fbcc77560898e0103e15ec4a6c302dbb68ce7c9f459adeb7f808179491022dc058e00bf6524925a49248506a508d0a4404ce5013fc50243807f9a40f8e6712087700fbb6fac4a34e012b931011e796051f017b920e4725099fa1f9d1c00579a8598ee6df7400dbbfacc56304dba3f8ff142009f56d7404abc01df3f860a862ab4314046ed508c78417e444da9733a8100f1ee9f58148eee8f9a111ddf842fd1c6dab2007ddc6f0db6c8836c86da0cfd2c245eab6b047bf50a02676a1a9f83c28c0a175c90338383a5d8078f430139c4c4e3b0112ee9c0113b615d38f60001018bd00a5e3673b81b00cdc925a492607f1776b00057c0097e373a0d2f0a175cfe0990749a012b927f1761250025f08a784880e6e480d1989325ca6103c1b68b202bbb604c724f168554c934e739d44e7394921134db00c5cfd9e6ac24c64000ff4a1ad10be38057db0293a393e80173c259eda340f8076fd3960131c9e7e268ee739c179ce52484dc300c554c1cfd9e6aed792dec03821ad1fbc11ef6d0081df00f9e0065c072e009e54c934fcecbc00ff8040cb7a00dfe28225db36c889a3ba0eb8fa38e5d2e44b4d6c9bf580fc38cc04ee7357604e389dde02c5dc6c2ba6db8db71b6e3fa03f77200f9db6d06cfca0067e6b00b600b9c853bc80aff57638eaed5d72373924294e6faed4e802be4cfcc5801adfaaa01e9f008dd548b4040e02af016f806ddc6ab8c070ee33fbf8037efc8062e5c8020700fbb7ebe500cb9fc5ddaf003fe0100053ff411be02f7ba14210fc3f4079e429d017f80f1d2c71a102496b5b6a00cf4a938479d10271f95b5013cafc
end
section
def P8.y7 : Nat := 0x15887a2c5cd401fe9718481e77e3affd009c30cd05802bd08196273823e414950d13f54323a2a22064792b02d0758a7401b74b911422a3c377fd60135f1e4d3168b8f9ba102380fc1f6001f2e4c9041e23ba3352250c2e86fa1eae9ba6d06d95acd0c40385d32ad8c3e9234ba6497aaaa1c268099d163e8881dadeb2e8c1af3f4694da3e6e9be6c715f61d81ab316ef2c1041ea6ee8cd48949b394340e7e12d108a3e0c11f3a655b53e8e9574dd36836503358b20b06b300fbab1b8c891d0089d29180f7ca561211a96440a00df098111e81ac63184f5a4d37c023760141ae90089e020dcfc8770fa5c632291ec1e5ce4a7734a92538c492d29e3b119b61b3a38a69ea436783e701d436a027d20f50026f0fd281103432adddc699b74932805d6756ed95200978037f1c11f24ac6f52469b42002bf82502fc787841c4707490aa87816e2a299db2805bcb2e3122301d3908017f305ae001823a21efacba20041ba34a6d18726cdf0065e750cb3d78084b07de402673d9068cab4915923496c694d9b7d1be6ff1ac301efc62d8e2dd0753c762336c3674714d201f7a6ab5b011bce889783611f552b1bd491a6d090084a5eb56a8822ea2db624973929dcd2b99165c11f102d7c01378081c038f0f6058160586100b21c4e01759d97a489b8c0df9e6c1e1345d0e0ba7089ec9c2282bfbd81b09dc58414a5d629022be1107223a0a74e8aaf935e020d6803ee03c78023988e34bae46e8861023127e3d98744331e4b225ad25ad004f9012605a70c00cb881ca78ec4a6c36249875219a00fb991cdcde806eeda3374492e7347d3b9a53231513050841282eb12fda9800adea0602f60f10f7a2dfc74036ed8263ca0eda5fa65d008dc2ea8d04f14c83e1d561a4e9fd64baa65d53e2c29607bb344923ca10862c28c7f6e3015bf405fb9e26d24e293432f013bc01ff01b3e761170381afeaadfee69e027ff10049f05d3b2800f1e7bbf035f80b5e01061fd9b68e8f6ed00eb4aea48b6b1f4f02f7c043e0237a01442551d55469366feb685d536506145c013f01b3601965448793b8e38cfefe02e7f402bb8185dc801f78e63a00f9c9a163ba013fd4670d7a63d522d6c1b0644200cf0e18383ee5806be1bbf74fa06c10b01c3b8cffcee000ef6db4a0dcef1009bf2492486df37d1d602b923d4b6b174cf538d39b7d30ce494e46df36fa3a6d448095faaa35d80b1faf200cb81a5e13b21e7de8cc50a2038028070a100077473a86c9eb6c00bf2057a8589e10e83dbbda3580504343c7b769e2d355d4c27c43efad75b434d9462607d1560060fd31dd41663483ba0f9641ccbfee05143838d9b5d38c28587a8071e0befc5a9f4fed6f4544371f00cbfee0389681db7420f0c7a4203c3c0b113859c32a07e8602102ba84076e59401af97cad8053c07fe900e9c03ee142058226852850d304e9afafc230e48fa3a74dab1425170693c8c048eeb3bb2301bbb3bb06670c76858a04e76fc7dc0e074ed90504bdc4821bcdb2a8581a7003836f9366d8058ec019a20149e38953fa54349fd528175c04ce140c0f8e601973ee7fd9d65bd005f8037e7e4c407ba2010be2f3579d1cf9a03b7c7300cb9f73cd4e9acbd54021f7b01b038be83df1b045fdd01e38415be6db71609470746b0e04e702d3b496466b7027bf501bfc44edb298eea0b31c4935dcd0f6233930e4739cee69d0016bfd6fa956a3a31dc0fc4820f7ada606535bd01dd543601c7800ffc4057a401283207c92402be014f620804ce03c73fb9a090b735019dc056940ab9bb3f350249c0008ddad692015f0317a1698058067e015f6808dc2a1256aa33659ce7f5926997544ce6db45500dbb69804d4efc22a0e3bf01b3a3a8502122fafd203e810df15a5a618a7f9f49a24ac3c0f3e00d8e204231fc0109c031f7ad5e980069ea0eda3300fbcc77560898e0103e15ec4a6c3017380b5d9673c6700f7d1b5007f91f94221c268e05678076f483fed401fe40042700c7deb5660d4327e013fc0906bba333c04ef0a9f8687fa8502d6014f2024e29286b760227762f10b00c9c9e67fb72c10217014fa12d0ba689805187851eb8e307e3c730db85b0a1f9438a00d882bc07277859dc251e493042c7e9f74e4f93748b146101da16ee23a34744923ac05aed0892ad6de18c4390b77467956b4181606f75024c04aff4074e402b80f4973abae38f121ec017703a13cb793692493869e164b3e3043e85d461e03cfe0843b49e4d47737bb929e67fb62340927d0968a4b063ee9c9f268063c28037d100f1e3986dc2d924a71892a8a30bc438f8390255c240778067f0cb0c0381c7f8072f18213d05fef115601afdfcb314b4203dbf54a884ab92ae4a9bfb44255c955dae4a8949870866dc869b72174d1300906f0a0f906a7e005c3a015f8019e013fb5a2dcedff83c4bf1011920dfb19f2690050a00cf68804cefea536188876807bc074fc037fea134c3a9832210139facf53f7ade538ebc3da16de82b777a00c9ce2b5005ea9f45c8042ed3577ec944626ef13a20005ced212373c316e038fe01db806bf000df8f2184fe035169ed380f03a6033f09816d83b66e9b3689dd38aa1e70603806bf002e1d00ae4a25a8768c497d1d17d86d93c3980e401aa28db8c3328b500261bab1908be95d3a74c090fd516de1937054fa2ead84b21e9d629856d25d174eb0d931b3689dd38a3aae3f45ffa56a013f80d45a01c7e8e7007ddb0043c057edead6b7f294568c497d1d17d86d9c90a419f87ce68e4142b10f7ee0bde9f4b0ada018f0a00cf689a4134fe97d1cf402382d1707e40277f4012bb0097c04279e26d248065f88e8fa3ac13dd419e22599321227f10cdf4754db374fa320925fcc1c43944258eaaa349b37f5b42ea961c8b276f59c66cd92b74739368e2b5860323c10f07f204dd64cdb474cdbe239b7d1d536cdd3e8c82497f09c82b450157dd49b44253b8b7a3a6751a4d9bfae2064dbe76f6a3366c1419d07122497f4e3aabbdd19948710c800784be3e8c305a83810f806fd1680510963a6751a4d9bb8372ea7141ed0ae1745dfc0007f809df3b7b45b368cb8231d446158ea4751e39b36af368d1f491b68e99b6bada3a9ce997d2a9d3a25fc2cf2663c80205966c0410b3c7e0183b8e71fbbe05aceb28065e89adeb68c20fb070167b0133909bcb96750b0066ee36c2730f47869253923468fa346859b7c4736f9b754e996954e9d12d38a0f68514b8043f03224e9dc71450e766019f0607a03bc04efbd6d19b39dbd0182f7a726d1cc3ac309a49515dc05ff01500e3d3e4fa3986dc71ca2494e3124b425f10cda5366e8b608268105c748e73f0b134ff1e93514ba6ed701a48e9b44752b1996cb3a00af80ca5fdbd600ef0067ff29bebadf5d72434df00a68cc5e18b002d3c089b1c222ec403071813e2f50423c3f3a201fb80c5dac8209c67e9ffa9104e9ed7a0103d914074ec062f1c8795c94127f201a92d097cab66d29d3a74cf2a58bbb300cfe003e3858ad3f8ff26a2dad10ffff233a6d11d3ec66d1c359d6b2c2f5803bc019f0eb4fe974e7336e38e77d92538c7f1fc13b2ef1cd9b579b468fa48db474cdb5d6d1d4e74cbe954e9d1249c5103ae8c2b69f01fe02779adeb66d9b39dbd64bdd0f63974042e0197bb8bac918ea230ac7523a8fc66d5e6d1a3e9236d1d336d75b47539d32fa553a744b4e281d7442b85d177f000fc1bd6cdb3673b7a03ba1ec72e8037c017ea8065eee2eb2463a88c2b1d48ea3c73fc
end
section
def P8.y8 : Nat := 0xe060733c7700f7b2a2a2147b38220846e0e3441f4411dc3173a3bfc083515fa8409facf249de41d69d45605cf68b09dd98925a532fa40b5a694c924f2c22f070a7ebfad739a3e8e73624ccab0ea005ba4df3a6b622beba65b16c1215243d9fad617d0313c7311c4524eacab7134d9ba742b7c009bda7408b80650c30d260237ee631a0a1c201bebadf420b23709ac7513100dddd27e09bae023988e1944686f0027701038139c07485de98e842850d0a4adc70403b05ebf2015d8097f1223605cfc53127c17afc7fa76d01ae316446d0b97101f0fa629a532d093d01c1237cd361ab4deb674091e14c77742c3dc8b6e605035f7aca01cf65c626b7ada371d35be223baa0010d720095fa00c459d91d639c38943468e8b2ace7333a33949328009df08aca9709da7063bb92ef25f9a5d4070edf556db82f5f900cf406b8c5a355b2b1a16517ca16d707de0223aa45f9a064dae19e0825888fc03087fe0eb68f990ab743badb3601c786b83b41e000b1c9f270b734a6c30173282bd767ac107c4bfe7c9f13a7c512c00f1883007be89205ff616279f53a81bf9f367ffc80026f0a412541c79bd84311c9d060430b0bbd40f4bbe9a8310e21f691e05ae38423636d246e81ae3499b6d096235703e8061107fb288037f16c035e057f631a30381d98a34654ab825dd11aec04340ea1c088e618a7f7671f46e34ba7459a66b8ce6dba56b9d3a74cdaef8bc06c7203c7174bf5718099e01f84141d2011e05632bcdd1b7d31676080db688e7d74df742556e75a012f74750081d8b38dd35298eea944c7468d4fe31487eabacb2574443fd8018fc4d58476169255e6e67d2a54929c674e9d368ad83da8fa012fea59f0070d07c83faf26145af9aded476b02368afae9e126c9d6e24c3cb873e0089414046e61c0217203473d67aae00ded0f321f38e7347083d0b300f7d19232002cb80c7f1c5807dbe274033f89e6fda032f01a3c0107f5279777f33b83b270466d5b41716010113a8df5558c4277c3c019e0819007d00c8f0f25614ec06a703ebc603b76801f3d6545d00f521c183dbdc32e9f474044f0a06afc524807e011c4386078468404ce4ff3ec2442207575b4755440139faa2ebe82d3e07f7e8fa3256cfa3a4d094f423a51008ee01b7ea9500e976aeed9a2a5f40107c3e15ec4a6c3017380c9cb9e33db070d8fc1108e1c0fc1c1f2000dbda08187c3c019ec6f610365873880013ec021e00cf2012506bd27ebbee50527aa4e292d2882a83382c05cea938a4b4a20fcb5224c039ebb8006f1049a07b4042d0178174d05de6aca9359596987d26ec01a083df006fc270edf5d6f92bff743b5f365958f60f0c638123f8102f00f6e800f9dc70259c2fee184a63fffd101c1db8b03ffffd93102679df53c5cba7c503fff303c646df81c5dbe6d8149e38953fba1dad18941d80201038f4b4749623855488ee4a4b4201c3aa75c26b04839602378202bd6834c879b7f0c3bd27ded25912911c42687b01df8023fa06972c9a492cac9dc4747cdba63b41cf013bc8bd8fa638029e011f7f4b401ff19603c63601f7e8025771c2efe8ec471cc116424e0033d2bd6ce8087c74b3e00e3cc77505f25145b29041268f8d993a6b24e20d43843d16be01d626e8887b50a0ef57c8056828721799f4c52307652d0f8e945143c9f0054e87561176cd942024a1c7ffffa93401bee9b2d16f5b46cc9d35927106a5050b018fbd2d9100d5879991638211db8b048a7a1ea8974e8dd34424da213d31c043802bfea583b4e88eb986c730db9ce36d9235a125a1923e6af466dd16c45024aa16d46e3e8f8dde980017edb30aec0fe2bb8a302424cda44e9dd94032e8992934a9d50eb0f95ce7cdb9ce5d72374e4924a6d0be6c97c45371b745f47d1f463f31035d7da6d76aaa2804ba02119be1f2f09962b84007dd93419ba4cb7a00bfbacad968b7bf5d33de980017efe0a10735a125a193b88a67292242c51088a7013f16bddac065841f7a00033c768042e13986dcf100c287ddc6ed60005fb6cfd12f097ecacb7a5b1249287100dddd341779ab2ceb24c22f17038bb7cdb0293c712a7f742f4e060f08f8e2590dc7c9592e08b74315125551705ed100019e3b488e027399b71ceefb24a718925a195d88d9954890a017f31c56e22ed600067bafb5a03a1223e019765452870d6b9ccdb8e777d92538c492d0caec46ccaa448500a86e3e4ac97045ba145c0fc2840fa93b9b769c09d21d7dac000af0077a57b4400067395c1a2923492595939b4d9ba742b7c0099c07dc5bd113e500015ec01bf083e8189e342890ff1d5d88d9b0d892d2100bbeb71f24899c7bb69014f1f0408a141fc01c441410dd16f5b486d596400878033dd3008f802be0033d2bd6d41ec87c809214090133fd74f9381fa59fddd94039887140ea4012f65bdc32c2a7e0fef4812aed0044e140b5f38b3ed1a3106bbf50a1045005784078745bf8797e05afeb264100dddd341779ab3f88be1d7de22610600a1c209a3a671fe19145174a3862b060033e10d2ae229f427a03d709a3a671fe00bfb5013bda48fa4ede9954fa3a5600a3d5ecfc3b2167bfa85dd12818606a63d2d0b4327369b37449694147016fda48fa4eb2ca3d1d2b075c0e4aa7608705f600dfc0afd02dbe23986dc55b322806857b129b0c05ce02d7a2e78cf6a0197a25b77a60008fbe5b84e017b7b46601f798eeac110d70a89b81f011385d6790e01afdeb690017e00afe2201f700b7dec00057005b4be19c980a07d78c058fcd6817fa2d19b60163b65a0dceaac044f02bb92493cdf36df37d1d7e5c8a012f4a01bf450a014f2604900db9ac57448065db4e8e092acd760237602aec181361578053c0faf180edd9fdfc040ed1343b56d1386848089d911ed0ca6b7602375e0b43336d0071cd62921a2c9217b1d50e7401bedb5005fa2583a0d2017fa323de513602970a01af00a78155c04eee301c3b8cfefe00df0097d16c013f053f92492df871cd5012d1a3468cfa366e9d619c929c91b374e9a537599ba7b4329add808ddff86f81c02378053d809df8102fc824fa2d1f36d769e0bd8ea86cb346564eabf4280b7fe017b1d2520287b597a00ff02ff9ac574496570da74552aec04d76d1a34e551a37f061f4c53e94da342524fe155f028bd007debaf741fd0067e0822cfe0007be8d3ff16056f885556d9b29364eab4d2f5b3a05af3188a6ee31bd23ef31dd5822638040f857b129b0c05ce02d7a2e78cf6a0197a37ada48ea76f557e393f634ea1e3cfa01efdeb690017e00afe2201f700b7dec00057c80036f68cc07e60200087dee196481edc0dce7b06b4b4b4b5ac49f015bdc3eb025381dddba0187e77835a5916b591bbf5940895dc0fefd1a343ba050393c234202c73fcfb002bdf7e2ff80197ea9500e9769b35d19e8e884ab929ce34e6df7554ee24090fd4beae0ffe6e92be7602df05e7b00e3c40aff1516e76f5bc9b6cef9c618974571a3be03c782f7c0d6ed82bf0fb20e973d835a5a5a5ad65ca55076202fc76e80d5ce0aed8ac417af0f17c0143baead80d1db42df803ffb040c70037d951fc772ad805fc042f0019f20009bf00307e9769556638040fcdec466f95a9ce7384fca739ce11d3bab86c3c46deda247c01ffd8202400df6545b35bd004fc0642adb6fcde8027e032156db3b956c02fe1510067c8005dfe98eea0b31c0207e6f6233656fc
end
section
def P8.y3a : Nat := 0xd1c224404299f35ac4ba425907326170e182c4310de1c306cb0c61114006914ecac5a74c71e5021ff0c235c59704d77a0415142020880869830e9ff04b83f2b1edf4fb14881077ec3054b0c3a5868c42271974c9fee982e84116c2441b0e4647058709f57c65cba8665a4058959802296872340ff090f6c8d159218617718aa958d082daf3f313b2bd15030e9d9f0f36948116498399cfa0c3dbd1e6c8d24232a7522b6da4c14354336a53add1f607e10e8237b2a2c40f01b001a85523848832b28e28b1c30c2e585a70199b39e36421021046f653597cc10928362c351a7619b6b830586146bfc60705e54aa21a41fc52a88690638a112c11a69c02ddc389d5a388b049b23a587c67248b0644840871fc4850f0bb0b58eabcfcc4c7492f9395e3c40d0cec5b7df38e30808695191718082072ece34fc2c1105dbab3eec3e33961860a193a2c810c3f9b8292323634362ca148325860673921011424e0e28f711020d850731538d3f0b04417d5e478f268b0ecc0434c045cc89004033822823468514372a09b050c0460b3820e142145460ad580941069234685061a1d980869808529c602081cbbc30c0e10fc24447d125448717f999c1d64081751808608a15647147ba8a1658286023059c1070a38220830c1071f89e3b93c243d4cd3b54d129d458cd2c263cfcace1b393c243d4cd3b5433b1efb92ebd631972ea00cd746af8b19a584c79f959c365aa21ea66b0f1228220686763df53efe14553fa61a4878ee4705fe1f46304923b70dddc840e9b827d8beb46d799692e7d21ea6692aa0778d527f874dc13ebf8c33de20861fce60c4aa81de239c2287f8986c495245414f8cb9a01ff3460213c75610fadbfe9e4d2f3467e5a474c95005a4d331521830b0db4d61fe0b60761228c304288488255de4511d8768855fbc878382a1aa450ee1ede8f37b242cb0eb822f602a105d6ca41c30e1c182fca357c5f5a369165364f532440f99aa4ffa7827d34eff70f35941734714635830fc1f60f65364f532441041941fabe3a7d197cd030067a1cb1a830506185cb0b4e1fae32448bbe137e0b16c3e3c948e12242043ca04208deca8b0f9bf393031cd116525d0ae2bd33541069f447a090c324e30382f322913b4831c5163bf2d3cd51c50fd30d186143c7db6e41c20705e78aa38a25aa26bede6810ce3aa357f1f2475c7c96087b69d28f92120b2da658cd9314c3490f35e100eefb92eb22c383f1fc619ef104308b72b091450f65c01da0a4a491db22c2c32067d56f42e11d0c7ff18c7309c4d6d066ba4825fa20bf0768c899230dca24c2c3411239322c208f6a3c48c4e4840387bff2480bdc1cf0e19c74181f2e97cb793584c066b0c0f960f4fbdbfc260b8434f999895e0b0cf5591c2ef912bb43d7489095866ef51d9eaef480219d2c7c338ea8d5ff94c18c9b0ba6070c97471828a0e102006823083e34471828e08408408231dababb7502783820e183dc440220523988241a0402326c204330ebf518f41021120c8e17650f0c1eea0440a07181083859064380823f345146668219a74c339408161068adb3a1f1d2b061c24584174d87091c186805ff010920c0223b0f0ed51dbc33a58fe2810ce963f7e34a091c187d248a746d226147cc20c1ab20daf2f972c200e66914e8da44c28f98b87e000ec34440ea722a94fbbf083050451a3036d2d030d0c0c3810c20c3830edc
end
end
end
