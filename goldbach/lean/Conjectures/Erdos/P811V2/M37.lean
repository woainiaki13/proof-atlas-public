import Conjectures.Erdos.P811V2.Digits02
import Conjectures.Erdos.P811V2.Digits03
import Conjectures.Erdos.P811V2.M32
section
section
open Nat renaming succ_eq_add_one → ZA, add_assoc → ZB, add_comm → ZC, lt_irrefl → Zz1
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open Filter Finset MeasureTheory
open eD bY eW dD d5
namespace cP.bwG
private lemma esG : ∀ a b:Col,a ≠ b→sP a.val b.val=jB a b:=by
  decide
private lemma dFg (m:Nat) (a b:Col) :
    adj m a b=adjacent m a b:=by
  by_cases ne:a ≠ b
  · simp [adj,adjacent,esG a b ne]
  · simp [adj,adjacent,not_ne_iff.mp ne]
private lemma bS5 (S:Finset (Words 3)) {q:Words 3} (hq:q∈S) (a b:Fin 3) :
    ((q a == q b) || adj (b9 S a b) (q a) (q b))=true:=by
  by_cases e:q a=q b
  · simp [e]
  · have h:=(gP S a b (q a) (q b)).mpr
      ⟨e,Or.inl ⟨q,hq,rfl,rfl⟩⟩
    simp [dFg,h]
private lemma crosses : ∀ a b:Col,
    ((decide (a∈({0,1,2}:Finset Col)) == decide (b∈({0,1,2}:Finset Col)))=false)→
    ((a.val< 3) != (b.val< 3))=true:=by
  decide
private lemma e9O : ∀ i:Fin 15,
    (picked i).1< (picked i).2∧jB (picked i).1 (picked i).2=i.val:=by
  decide
private lemma kO {d:Data} (complete:Complete d) {S:Finset (Words 3)}
    (m:b9 S 0 1=d.m) (u:b9 S 0 2=d.u) (v:b9 S 1 2=d.v)
    (cross : ∀ q∈S,jW ({0,1,2}:Finset Col) 0 1 q=false):Shape d S:=by
  apply bwn complete
  · intro q hq
    have first:=bS5 S hq 0 1
    have left:=bS5 S hq 0 2
    have right:=bS5 S hq 1 2
    rw [m] at first
    rw [u] at left
    rw [v] at right
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨crosses _ _ (cross q hq),first⟩,left⟩,right⟩
  · intro a b ab e edge
    have ax: (a=0∧b=1)∨(a=0∧b=2)∨(a=1∧b=2):=
      (by decide : ∀ a b:Fin 3,a< b→(a=0∧b=1)∨(a=0∧b=2)∨(a=1∧b=2)) a b ab
    have eq:b9 S a b=cP.e4 d a b:=by
      rcases ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact m
      · exact u
      · exact v
    have h:=e9O e
    apply (Ya S a b (picked e) h.1).mp
    simpa [adjacent,h.1.ne,h.2,eq,JO] using edge
private lemma kA {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    {d:Data} {S:Finset (Words 3)} (shape:Shape d S)
    (live:c7 μ 3 {p | support p=S} ≠ 0)
    {a b:Fin 3} {e:Fin 15} {ts:List El}
    (cut:TreeCut.ok d a b e ts=true) (ab:a< b) (edge:JO d a b e=true):False:=by
  classical
  let present (i:Nat):Bool:=
    if h:i< d.pts.length then decide (triple d ⟨i,h⟩ ∈S) else false
  apply bl3 cut (present:=present)
  · obtain ⟨q,hq,hEq⟩ :=shape.edges a b ab e edge
    obtain ⟨i,rfl⟩ :=shape.cells q hq
    exact ⟨i.val,List.mem_range.mpr i.isLt,hEq,by simp [present,i.isLt,hq]⟩
  · intro i l hi hl hroot
    let j:Fin d.pts.length:= ⟨i,hi⟩
    let c:Col:= ⟨l,hl⟩
    have hw:triple d j∈S:=by simpa [present,j,hi] using hroot
    obtain ⟨T,ext,atCell,_,p,hp,uniform,triangle⟩ :=
      Gv live hw c (laws.anchor 3 (triple d j) c)
        ((laws.uniform 4).and (Kx laws))
    exact ⟨encoded d T,ayA shape ext hp uniform (hp ▸ triangle),(zV _ _ j c).mpr atCell⟩
lemma cIS {ε: ℝ} {μ:Dist} (laws:Laws ε μ) {S:Finset (Words 3)}
    (live:c7 μ 3 {p | support p=S} ≠ 0)
    (hm:b9 S 0 1=1880)
    (cross : ∀ q∈S,jW ({0,1,2}:Finset Col) 0 1 q=false)
    (key: (b9 S 0 2,b9 S 1 2)∈alD):False:=by
  simp only [alD,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
  rcases key with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact kA laws (kO djt hm hu hv cross) live
      (a:=1) (b:=2) (e:=6) cTD (by decide) (by decide)
  · exact kA laws (kO djl hm hu hv cross) live
      (a:=0) (b:=2) (e:=6) cTv (by decide) (by decide)
  · exact kA laws (kO cTi hm hu hv cross) live
      (a:=1) (b:=2) (e:=9) cCB (by decide) (by decide)
  · exact kA laws (kO cTt hm hu hv cross) live
      (a:=0) (b:=2) (e:=9) cCH (by decide) (by decide)
  · exact kA laws (kO cTj hm hu hv cross) live
      (a:=1) (b:=2) (e:=3) cCC (by decide) (by decide)
  · exact kA laws (kO cTu hm hu hv cross) live
      (a:=0) (b:=2) (e:=3) cCI (by decide) (by decide)
  · exact kA laws (kO djq hm hu hv cross) live
      (a:=1) (b:=2) (e:=10) cTA (by decide) (by decide)
  · exact kA laws (kO djh hm hu hv cross) live
      (a:=0) (b:=2) (e:=10) cTn (by decide) (by decide)
  · exact kA laws (kO djs hm hu hv cross) live
      (a:=1) (b:=2) (e:=4) cTC (by decide) (by decide)
  · exact kA laws (kO djj hm hu hv cross) live
      (a:=0) (b:=2) (e:=4) cTs (by decide) (by decide)
  · exact kA laws (kO cTg hm hu hv cross) live
      (a:=1) (b:=2) (e:=8) cCz (by decide) (by decide)
  · exact kA laws (kO cTm hm hu hv cross) live
      (a:=0) (b:=2) (e:=8) cCD (by decide) (by decide)
  · exact kA laws (kO dFS hm hu hv cross) live
      (a:=0) (b:=1) (e:=6) djp (by decide) (by decide)
  · exact kA laws (kO dFJ hm hu hv cross) live
      (a:=0) (b:=1) (e:=6) djf (by decide) (by decide)
  · exact kA laws (kO dFY hm hu hv cross) live
      (a:=1) (b:=2) (e:=13) djv (by decide) (by decide)
  · exact kA laws (kO dG1 hm hu hv cross) live
      (a:=0) (b:=2) (e:=13) djy (by decide) (by decide)
  · exact kA laws (kO dje hm hu hv cross) live
      (a:=1) (b:=2) (e:=12) cTk (by decide) (by decide)
  · exact kA laws (kO djm hm hu hv cross) live
      (a:=0) (b:=2) (e:=12) cTw (by decide) (by decide)
  · exact kA laws (kO cTh hm hu hv cross) live
      (a:=1) (b:=2) (e:=14) cCA (by decide) (by decide)
  · exact kA laws (kO cTo hm hu hv cross) live
      (a:=0) (b:=2) (e:=14) cCE (by decide) (by decide)
  · exact kA laws (kO dFX hm hu hv cross) live
      (a:=1) (b:=2) (e:=12) dju (by decide) (by decide)
  · exact kA laws (kO dFR hm hu hv cross) live
      (a:=0) (b:=2) (e:=12) djo (by decide) (by decide)
  · exact kA laws (kO djr hm hu hv cross) live
      (a:=1) (b:=2) (e:=14) cTB (by decide) (by decide)
  · exact kA laws (kO dji hm hu hv cross) live
      (a:=0) (b:=2) (e:=14) cTq (by decide) (by decide)
  · exact kA laws (kO djg hm hu hv cross) live
      (a:=1) (b:=2) (e:=13) cTl (by decide) (by decide)
  · exact kA laws (kO djw hm hu hv cross) live
      (a:=0) (b:=2) (e:=13) cTE (by decide) (by decide)
  · exact kA laws (kO djn hm hu hv cross) live
      (a:=0) (b:=1) (e:=10) cTx (by decide) (by decide)
  · exact kA laws (kO djx hm hu hv cross) live
      (a:=0) (b:=1) (e:=10) cTG (by decide) (by decide)
  · exact kA laws (kO cTz hm hu hv cross) live
      (a:=0) (b:=1) (e:=9) cCJ (by decide) (by decide)
  · exact kA laws (kO cTp hm hu hv cross) live
      (a:=0) (b:=1) (e:=9) cCF (by decide) (by decide)
  · exact kA laws (kO cTF hm hu hv cross) live
      (a:=0) (b:=1) (e:=6) cCK (by decide) (by decide)
  · exact kA laws (kO cTr hm hu hv cross) live
      (a:=0) (b:=1) (e:=6) cCG (by decide) (by decide)
end cP.bwG
end
section
namespace q9
def vI (f:Fin 6→Fin 6):List Nat:=List.ofFn fun i=>(f i).val
lemma d6X (f:Fin 6→Fin 6): (vI f).length=6:=by
  simp [vI]
lemma a0W (f:Fin 6→Fin 6) (i:Fin 6) :
    (vI f)[i.val]?.getD 0=(f i).val:=by
  simp only [vI,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
lemma dDt {f:Fin 6→Fin 6}
    (hf : ∀ i j,f i=f j→i=j): (vI f).Nodup:=by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j hi hj hij eq
  have hi' :i< 6:=by simpa [vI] using hi
  have hj' :j< 6:=by simpa [vI] using hj
  have e:f ⟨i,hi'⟩ = f ⟨j,hj'⟩ :=by
    apply Fin.ext
    simpa only [vI,List.getElem_ofFn] using eq
  have e' :i=j:=congrArg Fin.val (hf ⟨i,hi'⟩ ⟨j,hj'⟩ e)
  omega
lemma dDu {f:Fin 6→Fin 6} :
    ∀ i∈vI f,i< 6:=by
  intro i hi
  obtain ⟨j,rfl⟩ :=List.mem_ofFn.mp hi
  exact (f j).isLt
lemma dE1 (mask:Nat) (moves:List Nat) (offset acc j:Nat) :
    (relabelAux mask moves offset acc).testBit j=true ↔
      acc.testBit j=true∨ ∃ i:Nat,moves[i]? = some j∧mask.testBit (i+ offset)=true:=by
  induction moves generalizing offset acc with
  | nil=>simp [relabelAux]
  | cons k ks ih=>
    by_cases hm:mask.testBit offset=true
    · rw [relabelAux,if_pos hm,ih]
      have hlor: (Nat.lor acc (1 <<< k)).testBit j=(acc.testBit j || (1 <<< k:Nat).testBit j):=
        Nat.testBit_or acc (1 <<< k) j
      rw [hlor,Bool.or_eq_true]
      have unit: (1 <<< k:Nat).testBit j=true↔ k=j:=by
        simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
      rw [unit]
      constructor
      · rintro ((ha | h) | ⟨i,hi,hm'⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨0,by simpa using h,by simpa using hm⟩
        · exact Or.inr ⟨i+1,by simpa using hi,by simpa only [ZA,ZB,ZC 1 offset] using hm'⟩
      · rintro (ha | ⟨i,hi,hb⟩)
        · exact Or.inl (Or.inl ha)
        · cases i with
          | zero=>exact Or.inl (Or.inr (by simpa using hi))
          | succ i=>exact Or.inr ⟨i,by simpa using hi,by simpa only [ZA,ZB,ZC 1 offset] using hb⟩
    · rw [relabelAux,if_neg hm,ih]
      constructor
      · rintro (ha | ⟨i,hi,hm'⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i+1,by simpa using hi,by simpa only [ZA,ZB,ZC 1 offset] using hm'⟩
      · rintro (ha | ⟨i,hi,hb⟩)
        · exact Or.inl ha
        · cases i with
          | zero=>exact False.elim (hm (by simpa using hb))
          | succ i=>exact Or.inr ⟨i,by simpa using hi,by simpa only [ZA,ZB,ZC 1 offset] using hb⟩
lemma ebN (p:List Nat) (m j:Nat) :
    (relabel p m).testBit j=true ↔
      ∃ i:Nat,(a5J p)[i]? = some j∧m.testBit i=true:=by
  simp [relabel,dE1]
lemma bEi (a b:Nat):jB a b=jB b a:=by
  simp [jB,Nat.min_comm,Nat.max_comm]
lemma dS1 : ∀ a b:Fin 6,a.val< b.val→
    edges[jB a.val b.val]? = some (a.val,b.val):=XJ
lemma ckb : ∀ k:Fin 15, ∃ a b:Fin 6,
    a.val< b.val∧edges[k.val]? = some (a.val,b.val)∧jB a.val b.val=k.val:=by
  decide +kernel
lemma dwu {f:Fin 6→Fin 6} {a b:Fin 6} {k:Nat}
    (h:edges[k]? = some (a.val,b.val)) :
    (a5J (vI f))[k]? = some (jB (f a).val (f b).val):=by
  simp [a5J,List.getElem?_map,h,a0W]
lemma dwv {f:Fin 6→Fin 6} {a b:Fin 6} (hne:a ≠ b) :
    (a5J (vI f))[jB a.val b.val]? = some (jB (f a).val (f b).val):=by
  by_cases hlt:a.val< b.val
  · exact dwu (dS1 a b hlt)
  · have hgt:b.val< a.val:=by
      have:a.val ≠ b.val:=fun h=>hne (Fin.ext h)
      omega
    rw [bEi a.val b.val,bEi (f a).val (f b).val]
    exact dwu (dS1 b a hgt)
lemma b9o {f:Fin 6→Fin 6} {m n:Nat} (nBound:n< 2^15)
    (_hinj : ∀ a b,f a=f b→a=b) (onto : ∀ a, ∃ b,f b=a)
    (hbit : ∀ a b:Fin 6,a ≠ b→
      m.testBit (jB a.val b.val)=n.testBit (jB (f a).val (f b).val)) :
    relabel (vI f) m=n:=by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [ebN]
  constructor
  · rintro ⟨i,hi,hm⟩
    have hlen: (a5J (vI f)).length=15:=by
      simpa only [a5J,List.length_map] using (show edges.length = 15 from rfl)
    obtain ⟨hi',_⟩ :=List.getElem?_eq_some_iff.mp hi
    obtain ⟨a,b,hab,hs,hiEq⟩ :=ckb ⟨i,by omega⟩
    have pair:=dwu (f:=f) hs
    have he:=Option.some.inj (pair.symm.trans hi)
    change jB a.val b.val=i at hiEq
    have neq:a ≠ b:=fun e=>by rw [e] at hab; exact Zz1 _ hab
    rw [← he,← hbit a b neq,hiEq]
    exact hm
  · intro h
    have hj:j< 15:=by
      by_cases h' :j< 15
      · exact h'
      · have hg: 15≤j:=by omega
        have hi:n< 2^j:=Nat.lt_of_lt_of_le nBound (Nat.pow_le_pow_right (by decide) hg)
        rw [Nat.testBit_lt_two_pow hi] at h
        contradiction
    obtain ⟨a,b,hab,_,hjEq⟩ :=ckb ⟨j,hj⟩
    obtain ⟨u,hu⟩ :=onto a
    obtain ⟨v,hv⟩ :=onto b
    have ne:u ≠ v:=fun e=>by
      have eq:a=b:=hu.symm.trans ((congrArg f e).trans hv)
      rw [eq] at hab
      exact Zz1 _ hab
    change jB a.val b.val=j at hjEq
    refine ⟨jB u.val v.val, ?_, ?_⟩
    · rw [dwv ne,hu,hv,hjEq]
    · rwa [hbit u v ne,hu,hv,hjEq]
lemma dKj : ∀ (a b c i:Fin 6),
    let lower:=(1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
    let mask:=if lower.testBit 0 then lower else 63 - lower
    mask.testBit i.val=true ↔
      if a=0∨b=0∨c=0 then i=a∨i=b∨i=c else i ≠ a∧i ≠ b∧i ≠ c:=by
  decide +kernel
lemma cMG (f:Fin 6→Fin 6) (i:Fin 6) :
    (ad4 (vI f)).testBit i.val=true ↔
      if f 0=0∨f 1=0∨f 2=0 then i=f 0∨i=f 1∨i=f 2
      else i ≠ f 0∧i ≠ f 1∧i ≠ f 2:=by
  unfold ad4
  have h0:=a0W f (0:Fin 6)
  have h1:=a0W f (1:Fin 6)
  have h2:=a0W f (2:Fin 6)
  change (vI f)[0]?.getD 0=_ at h0
  change (vI f)[1]?.getD 0=_ at h1
  change (vI f)[2]?.getD 0=_ at h2
  rw [h0,h1,h2]
  exact dKj (f 0) (f 1) (f 2) i
end q9
end
section
end
section
namespace bF.Recursive.Mh
private def cMJ:List (dH plan):=dH.rows plan 24 0x100830020ca073201cd6073501cd2073001cc0e05031900c6b031a80c69031800c60600014e40435010c40434010d00334008d0013
private lemma dVH:cMJ.all dH.ok=true:=XJ
private def cMM:List (dH plan):=dH.rows plan 24 0x35512891280c35830c20c306014166c059ac1663059a81661059a0166005982c2a0a36824ca0932024e60930824c00936820e0083
private lemma dVM:cMM.all dH.ok=true:=XJ
private def cMP:List (dH plan):=dH.rows plan 24 0x4633631630635430808b40d08458a401541809e101409ea81804e081804e801200e6a94189417941e84e5845d445c44a644
private lemma dVP:cMP.all dH.ok=true:=XJ
private def cMS:List (dH plan):=dH.rows plan 24 0xa155ba8aa5a854eee2a570152b70a958054ad42a36a150b50a7db0651a008a348084690120510600aa0301540402a8040550000a45ff47444207b46b06ac6
private lemma dVS:cMS.all dH.ok=true:=XJ
private def cMV:List (dH plan):=dH.rows plan 24 0x30b15a8586d42c16915fb38afde857ecc2bf6215fb00afda857ad42bb6a15cb50adda856ad42b378158b80ac5a455ece2af65157b08abdc055ec02af75156b
private lemma dVV:cMV.all dH.ok=true:=XJ
private def cMY:List (dH plan):=dH.rows plan 24 0x50b8dd45c2ea2df6a16eb50b6da85b2ea2d76a16ab50b4d845a2f02d16e168b50b3da859ad42cb6a164b48b1d9c58ef42c766163b10b1d8058eda2c56e162b
private lemma dVY:cMY.all dH.ok=true:=XJ
private def cN1:List (dH plan):=dH.rows plan 24 0x30bed885f6c02fb7517cb50bdda85ead42f36a178b48bbd9c5deca2ef7a177b30bbd805deea2ed6a175b50ba5a45cece2e77a173b70b9d985cec02e76a172b
private lemma dW1:cN1.all dH.ok=true:=XJ
private def cN4:List (dH plan):=dH.rows plan 24 0x50c65e062ee03176a18ab50c4da8622d430f6a186b50c2da8612d43076a182b48c0d9c606f430366181b10c0d80606d43016a17fb50bf5a45f6ce2fb7a17db
private lemma dW4:cN4.all dH.ok=true:=XJ
private def cN7:List (dH plan):=dH.rows plan 24 0xa119d8c8cac846364230ba117dd08bae845b7422cb1915dd08aae845374228ba113d831432d6a195b50ca5a864ed43256a191b50c85d463eea31d6a18db
private lemma dW7:cN7.all dH.ok=true:=XJ
private def cNa:List (dH plan):=dH.rows plan 24 0xa124dd0922e848f74246ba122dd0912ce48776243ba1215d0906c64817423fba11f59c8f6ec47b6323cba11dd908eae847374238ba11bdd08dae846b74234b
private lemma dWa:cNa.all dH.ok=true:=XJ
private def c3q:List (dH plan):=dH.rows plan 24 0xa130dd0982e84bf6325eba12edd0972c84b77425ab192cd8c962c84af74256ba12add0952c84a774252ba128dd0942e849f7424eba126dd0932e84977424ab
private lemma dKx:c3q.all dH.ok=true:=XJ
private def c3t:List (dH plan):=dH.rows plan 16 0x16509bae84db7426cba135dd09aace4d376269b21345d099ee84cd74265ba13259098eec4c56c262b
private lemma dKA:c3t.all dH.ok=true:=XJ
def e9i:tL plan:=
  ⟨.anchor ⟨4,by decide⟩ 2,cMJ ++ cMM ++ cMP ++ cMS ++ cMV ++ cMY ++ cN1 ++ cN4 ++ cN7 ++ cNa ++ c3q ++ c3t,10,0xf6000001a400000f617c6400000000481a4000004817c6300000000f61d800000003d868190000005718c6f00000000f61d800000003d868190000005718c6e00000000f617c000005d18c00000003d864000631bc00000003d864000631b8000005000000000f61a40017c680000014000000f61a06f0000014000000f61a06e1d86d0000014000000f61a00000050000003d8681b45c⟩
lemma e9j:e9i.Fj=true:=by
  change (cMJ ++ cMM ++ cMP ++ cMS ++ cMV ++ cMY ++ cN1 ++ cN4 ++ cN7 ++ cNa ++ c3q ++ c3t).all dH.ok=true
  simp only [List.all_append,Bool.and_self,dVH,dVM,dVP,dVS,dVV,dVY,dW1,dW4,dW7,dWa,dKx,dKA]
lemma eoh:e9i.Jp=true:=XJ
end bF.Recursive.Mh
end
section
namespace A9
open dD
structure Facet where
  mask:Nat
  larger:Fin 32768
  seed:Nat
  permutation:List Col
structure Removed where
  mask:Nat
  seed:Nat
  permutation:List Col
def e0u (xs:List Col) (i:Col):Col:=xs[i.val]?.getD 0
def eua (new:List Nat) (r:Facet):Bool:=
  decide (r.mask &&& r.larger.val=r.mask∧r.seed∈new∧
    Renames r.larger.val r.seed (e0u r.permutation))
def dSM (bad:List Nat) (r:Removed):Bool:=
  decide (r.seed∈bad∧Renames r.mask r.seed (e0u r.permutation))
private def Bl:Nat→Nat→List Nat
  | 0,_=> [0]
  | n+ 1,s=>
    let lower:=Bl n (s / 2)
    let even:=lower.map (fun k=>2* k)
    if s % 2=1 then even ++ lower.map (fun k=>2* k+ 1) else even
lemma dXe {n s m:Nat} (bound:m< 2 ^ n) (h:m &&& s=m) :
    m∈Bl n s:=by
  induction n generalizing s m with
  | zero=>
    have hm:m=0:=by simpa using bound
    simp [Bl,hm]
  | succ n ih=>
    have halfSub: (m / 2) &&& (s / 2)=m / 2:=by rw [← Nat.and_div_two,h]
    have halfBound:m / 2< 2 ^ n:=by
      rw [Nat.pow_succ] at bound
      omega
    have halfMem:=ih halfBound halfSub
    by_cases even:m % 2=0
    · have mapped:m∈(Bl n (s / 2)).map (fun k=>2* k):=
        List.mem_map.mpr ⟨m / 2,halfMem,by omega⟩
      simp only [Bl]
      split
      · exact List.mem_append_left _ mapped
      · exact mapped
    · have hm:m % 2=1:=by omega
      have hs:s % 2=1:=(Nat.and_mod_two_eq_one.mp (by rw [h,hm])).2
      simp only [Bl,hs,ite_true]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨m / 2,halfMem,by omega⟩)
def Bm (facets:List Facet) (removed:List Removed) (s:Nat):Bool:=
  (Bl 15 s).all fun m=>
    (facets.any fun r=>m &&& r.mask == m) ||
    (removed.any fun r=>m == r.mask)
end A9
end
section
def P8.y47 :Nat:= 0x5bc3258ef120836a0e041c04300c04e0401c884723ca68590014c1320311f1488142dc4c06c763c619cb5081b0887902f8612f3e603b220582843c206b8588f8d03158802858eca95032ae4502f91ce25952c3d88610116a1181a426d0296f70440dd85bc04062b38770030e166021ec806e821020a0dc328021d90e20c10ec29aa11402fc148c08689110a1c2440562a0c14482465cc034015712210d2618181298e3001232e400340badb6f8e1c24c00ad852c8ec8142018e792778c814080a81880d10d243d00ceff03fef161fe0ba001f90ea002561ec8038402c3008620503107b1c03b0186e1ad473686000454a9691880e8186c807715103436c826b8e010c4006448285280a170cd82a0009c31686a21454282c3100841a86100190db20818fe1828041451d810486a00460140542c142c140c6681e18fb76bc18a818b11110dd87200390cea5b03f83064c3f800c40b229eee14ba141fffc82814482c1430111001230245428e7ff087e4083c00a8288067f798279d0189002ae6044ba1c4009543cff710819021550ef5ff8e3d8405b61dd0105014086f99ff1141660ebc11e222387002cae47c00193873ff08630cc0075e1e800fd4504437c0481e7ff019c0502ff261e2876f5082b10ebc0856193f1682c83f4a080915c87e000b0c90280b7e80c62f09748e3c04c2242016828c014cb0a46c0528e10987907da0e064f6e09c018482170f3f00032301618f411e432e0a740446380aee7efc7bca06811bd6140408e0a58fd05f9002c1a03cbff040ff9001a686b0cbf611521a802a152a8e01bab101ad2ec96fc1382f1b412a206906008843180660a3c041f10e0002082f9010e47027042d028a14c409c81510a1c0ac01bfe402809c3b9fd402bfa060e068b6a0ac10148b9ff5c83a15d600382992181470fc873c04ae04fa190008430ff01880d18703fa9fbf220120452bbc02505040a0104187580297890e8e7fe0816044a3abc112cf18026961b216b029ec115c7180111a1541780084888343380088e2f0c442840c3900020a7d04bb0dda184430d82052202090cc60c8e199830ff607042816040403e24348e1be809006cd286614f812003cfe48b44a3aff4411c3795c6ff8c4d868caa0a14330c3030620d61aff422c43355c065886958b8090420511c2005d969840682a44305c4ff801c0e04808614ff2a100a2808480a07fffffe0244271c3f7efffe008505e1807f2030282401f0cf09cb4424040a1186100180bff006c3a0807dbbc0807881e08002fc809078ffb4
end
section
def P8.y48 :Nat:= 0x21e402228ac4840483004308010710c060a21e021e18231ca16041e30fc0909839786300a90c60000080010502ae152014a58553250210f0e9e18481433d012312d80413f0e2004e389d09888c8318900f966e8ea50c8214202970489150848b850ec2880897882456961245621e221e308a78af7083c60c609c801c08780043a160e0880e1ce6c38870b59b0f97fc8028021a7090ba1b150c20a11363b681280510009a8f10074242182d3850c4977b2ce8491812b02de24203b0a298008e81278e1e446c4bccb1002011c8004c4a5817f128e140a36192028381570a050d221ad8505dfd701e061081ed8a2294873730f0001c28c012605f803861d98710018617200832a1cbc129c37ff2061086204081d1cb42840821dc71c86e004f2184007c30b0ee510282011800026d0c940c62004096051c868001424c06018400804310082080f120a1021050b24030cf82880c2054328ec820a1286279db15020200a06104010301b64ca141fbfc82814682051ff00613966dfdc2142b31e1fffe8103814482c143004704861d4dc002c289f7fd04afa794013063930085000a670c20049a5f02410affddeaf79c1307f89626431040439af0448249c133870409ff061c070cfc11eefc1025056e1df81170117d87003dfe1432816d0084561d400a6c3a78216f87900150c0d0122051a1c7c100c71c584118ef30486042218fc106c320820e86005dfbff003f2c2c70edc0104ae1ce0c206a43a642404b1e12103873febfaf01ba80ac03c392d904b83c1c7fb82f02218f065c38fc844212f0008154000c18400aeb460460dd4fdf8ff03e62d068a00a58f10d0e81ff80f7878302206811e18af67bbcf7830b1143490a3b0c3c1607b41a0813d60d17505182027173ff08ca1bea7ebc82c0fffb810113c8561f04a90401e7ff5a17042aa1060b5b8bfeb078328150ce638e433212a00170ce0485c33800a1a2e048c29ec11b054001860c861020807fe200c14f6082e18c01101120ae4157e08425accb5612d003a24b21841f600501c30f82089e01041614f808f028ec3010245067c04030c5808b828a5a3282150912470f3fa083f0a3c1e08014c24250d0fffc0d76bc120098488ee18fea02400b068b20057d795cd0c580a18080105e1598088e1b800a056fff86538604bfa0806ab89ff03c244498297050800fcfe7ff80ce61e0e86cbea0800984c0806ef441c1579ffc00f8f814003f9e9753fc02793c100f76f81008d813700a1970b83020d7800186107bfe80800180c38
end
section
def P8.y4c :Nat:= 0x8804b0a790c41c44206a1b800043000a8002f00e1020187d62f802fc36c2058107010f011c0c865234744e1800084911fb221a641e22184239c0040858ca64614461918109f977003e359fe1042181c0c326850828860eae9f408da0438c4c4007057d312422593b96206b42c400bec389a0beb04570c2202c47859160b66b0e80086e41e7010b2a730014042ae7d58762840880e81000a02142704d1850970b6e05e8292c2c1450c813112ce14461a8004dcb8031861586aa159c4860509213e214500b1c30805986e32db0a119e1a1533f8612de8e01d022049dc1100a265cea045121c1f7f843e852370b0604e13c7608980941c39003860f5874004eb0c40b618e00a0811d0a4415620160a3018288010cb1d860f0cfe1b4005430e8e000181440740c2824285cb3080820a18824804902b654c0c50f431015880ecaa0183010200daa11862370fd461067a1efc33dffa125f7121d8e274c600ee9967bb8070389320907fff210c040a180469088c761021780b5fbe60a22209e042aa1df82102f87090c3812a00251c20203fc0487761caf778408106c07b015138c34385effc9750483f1e112139a154e084218801effbc8241a27f8432140edc38c44ff000e08868ad081470e4001218eec20c143f800a861f3083630f10084c0b6015c021bf0e34c2d24b0302850f821b187029e0cdc042861c0b8a040cc344822a0a470df4091c34025e1f0c9014780a80fc3fbf8424e10c97b7dde7f048d4a9b82030bc859782008e6830820045a61cf2fb800783c18ed78631304c11953873e80b0018451d4120c1c31761a81420183015d6884b12750cc5690318030181002f1bbfeb1240896c3cfe84060a1babecf60d03f301f227854302231de1903fec0068810435f80e14fd81ef069c39a6570cbfe0a0d17343182717412aa88e58c009c32ff01fffc81fcfe1c440a3fadfbf18cf2c7c2a2854d0aae243e99e913112155ce84a8013cf1802a860f0ce0096184006055800c0a3004644a25a01f6c4288100120104102430690c34010408387700231c03e10200860500820c0a02fffff020907c34ad0cf97fa2006180b020543614ff801404040400c46404800f8ff405042a4815861f3f9ffe012c9a0806bb5e54110cd56b4140092b95bfc003f5e572c86e385437a7d60400462504020221012cbff01acd201fffd808078ffbff00888808002818ec3a08001fb8481fff0106cb6a09002f8ffc
end
section
def P8.y4d :Nat:= 0xf9008880ab8712040415c00002a82c083c7c097840081121470b900610c8f06308881429e7c406c76d4443ccc10851060b10f08761443e1c4412dcb5286051d90111f502c2c24602219a468498590850b04808ec2880897a6000a1014080b381391a100496044c29a76c83c6124c3958f4ffa05e04808072207126014261940820dcb200ed08430a001444086505901588058eca031a0c12f90c34a8c0ac4415c72886118164c08900920508e23b00071dc008e01732ab90d308a6c30302778620084156e18f02c840f6c440808f09fc3b3fef0823e879fda0c4511e1029ec1068c38402008630039c16c004dc4cec10f4c388020611b0bd50d9015e2281618981014700c84260a4804942b700e818400680c1006d2174735030d030e0c862030201d8202a0454486050503065d860a21050b10051d838010c0028040c30b051f6eda953b102015030d900ecaa34080a672dc00d29bc00c18598a874229dee028248a0416382c1430111001228244428e7ff487b0140130639100010fd0b00046218404204043fd4040a2fffbbd7fe382404f1307e0685e08f1112022b0e2004802e000a743afe84168878c043ad0e30120a2843e1c38104436fff2324140590179e6d8e03b4bfdb47df847ea0e03e809c641b2262425c000c7c3b27b404e0ac141f0290042a82eee7efc7bc0fe0641027d31c013d0a7b81e0b11c310d40c1a21e6387f817e408006fe03c19222cb5d5fdfa0c0a5132a80ec96941382f1b412a2802a1892c3816ff81e0e510a7b0c90082d63cec338023867abddf02820491cd16f01f82029174703cc2f82b0fb7f50913850d3873fa9faf1020a03fe03fc08040c080374a70ceb71bff6118f412a410079ffd685c10af9484861d3c1264142ca9b093d02431a030406045808dc3081040b0ab003e246003008f476a86bf04150c3ffc187c6a01c219431b22107d80a181614004804106853e0201960209002f1c7a0d00f81828089470ff43f042a12698e1bd808016c728012c4005218000a817786ebf08311d5e57341201d87c100d290682a021e040a854e284308e7bfd0c241420d41844290001c36fee008290a2bfa0806cb89ff0100193c7e5c3235389bfe2844287cfe7ffc00a4f278241bbdf02590b430fdc0600c01867ffc809076fbc08009844c1007c3e09074ba9fe002c1a0a00580bfe0048480a078b99ff007c6e09003fff0fc
end
section
def P8.y54 :Nat:= 0x3e4022214e198884043f412ad0700142008042ac083c6420803808380921981760a3c144121df851142b4b1db51119241b0ce002c087090ec7880a248e300d50c82b844108809c08630210f110a128680518682876144044fcb07a4398031090c280ab225e00b7b641e489902dc0156c3d70502ff003943050b2af0e1f3fe818391028b855586a5000c16259619f913a0212c46fa39ac3081d88058ecd16089ed9f0630504241c15661bcc728083087896330d6000c4ae0173221b051b051d903304a05bc2918111090160c91ee8921980b39dee1043e160209ce5937c3a1487200c809f100b2c251c14e10ae3880178950305031d82858582a03012dc06a4140c146005e188c33212204b05201d902c002444291811d8600a0621424154420a162380428d4317a873edda5401a061050102a163b20051d8a0640100a161a80f1ce088c0099136fee0814f8f0ffff41007244214160a180238c99139efe043581673fd044120a0026802380057982002557bee81000903dc403fc0202b83fa3eff7fa00473e831dff78888e161871bfea0fc9a08601824023b1fe003f61d7f8686481e48b36015186fdf4610e70c7d0518090411a1b543238e03babdef03e1d03dffa025019a162244f81ff7b4187db87b0422202402219b25c308015d6eff80d01f68106030681f4f78106c4360a01bffeb07b85c2813c4404b2186eafb3cfe80cb274308887818064b6a0fc178da08510358070c54300c1007bbf0003a03d600583a0796f88c290006e439f483880818f100370ce00f068bc370c0081f5f78345d40fe0809c5cffb869123fa9def01203f0cb717fd6118f412a410079ffd685c10af14678400cc32e0aa00631d1e79c0040d14867b8085c1460082183c33801b8610010156002028c0047058800b687bf041f0c03ffc202c2b800e114810429862a1405010342804106853e0201960209002f1c700c5810100f8417a1bc7fa1f029500b2d050b63863586b00ae1403fd8429a61a2120241a6c925435f55ad05000c7639c188ee00385c2e080148a3ca414544b6fb824012fe8201a900d012e869a8d0c3d0df5f181412017074120817fe0d97141002005f379b400a1a5b1e840a85700030ae00107bfdfff00283c1e0907effc08001bcffe00583808002c4c0802001fcf4ba9ffc
end
end
end
end

section
open Bool renaming noConfusion → Z4, and_eq_true → Z5, not_true → Z6
open Nat renaming mod_lt → Z7, zero_testBit → Z8, testBit_and → Z9, mod → ZA

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
end
section
end
section
namespace f7
open Finset MeasureTheory bY eW D7
open iF hiding pts base hit rV nS groups Xk a0H a5P aj7
private lemma dX4 (a:Nat):DX a< 3:=by
  unfold DX
  split <;> decide
private lemma dEL (a:Nat):wN a< 3:=by
  unfold wN
  split <;> decide
private def EY (m:Nat):Finset (Fin 6):=univ.filter fun i=>m.testBit i.val=true
private lemma Qz (m:Nat): (EY m).card=population m:=by
  have he: (EY m).map Fin.valEmbedding =
      ((List.range 6).filter fun i=>m.testBit i).toFinset:=by
    ext n
    simp only [EY,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hi,hb⟩
      exact ⟨⟨n,hi⟩,hb,rfl⟩
  rw [← Finset.card_map Fin.valEmbedding,he]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
private lemma ayH {ps:List Nat} {x:Gq→ℝ} {mass0: ℝ}
    (hm: 0< mass0) (hx : ∀ q,0≤x q) (hun:EZ x mass0)
    (had : ∀ q,0< x q→ code q∈ps) (q:Gq) (hq: 0< x q)
    {c:Nat} (hc:dto ps (code q) c=true):False:=by
  let a:Fin 3:= ⟨DX (aTo c),dX4 _⟩
  let b:Fin 3:= ⟨wN (aTo c),dEL _⟩
  let rs:=dTX c
  let cs:=dTW c
  simp only [dto,Z5,decide_eq_true_eq,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨_,hNot⟩,hCard⟩,hAll⟩ :=hc
  change rs.testBit (coord (code q) a.val)=false at hNot
  rw [sO] at hNot
  obtain ⟨σ,hσ,hLinks⟩ :=Fy hm hx hun
    (A:=fun w=>code w∈ps) had a b hq
  have hsub: (EY rs).image σ ⊆ EY cs:=by
    intro l hl
    obtain ⟨k,hk,rfl⟩ :=Finset.mem_image.mp hl
    have hkBits:rs.testBit k.val=true:=(Finset.mem_filter.mp hk).2
    have hkne:k ≠ q a:=by
      intro hh
      subst k
      exact Z4 (hkBits.symm.trans hNot)
    have hσne: σ k ≠ q b:=fun h=>hkne (σ.injective (h.trans hσ.symm))
    obtain ⟨w,hpw,hwa,hwb⟩ :=hLinks k
    have hv:=List.all_eq_true.mp hAll (code w) hpw
    change (!rs.testBit (coord (code w) a.val) ||
      coord (code w) b.val == coord (code q) b.val ||
      cs.testBit (coord (code w) b.val))=true at hv
    rw [sO w a,sO w b,sO q b,hwa,hwb] at hv
    have hneq: ((σ k).val == (q b).val)=false:=
      beq_eq_false_iff_ne.mpr (fun h=>hσne (Fin.ext h))
    have yes:cs.testBit (σ k).val=true:=by
      simpa only [hkBits,hneq,Z6,Bool.false_or] using hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective,Qz,Qz] at hh
  exact (Nat.not_lt_of_ge hh) hCard
private lemma aTl (q:Gq):coord (code q) 0=(q 0).val:=sO q 0
private lemma aTm (q:Gq):coord (code q) 1=(q 1).val:=sO q 1
private lemma cDy (q:Gq):coord (code q) 2=(q 2).val:=sO q 2
private lemma Y9 {m:Nat} {i j:Fin 6}
    (h:i=j∨dD.adjacent m i j=true):linked m i.val j.val=true:=by
  rcases h with rfl | h
  · simp [linked]
  · have hb:=(Bool.and_eq_true_iff.mp h).2
    change ((i.val == j.val) || m.testBit (dD.jB i j))=true
    simp only [hb,Bool.or_true]
private lemma bwV (i:Fin 6) :
    decide (i∈({0,1,5}:Finset (Fin 6)))=c3y i.val:=by
  decide +kernel +revert
private lemma aTE (q:Gq) (a b:Fin 3) :
    rV (coord (code q) a.val) (coord (code q) b.val)=jW {0,1,5} a b q:=by
  rw [sO,sO]
  simp only [rV,jW,bwV]
private lemma aKZ {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (h:gT μ s {0,1,5} true p) {m u v:Nat}
    (hm:b9 s 0 1=m) (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v) (q:Gq) (hq:q∈support p) :
    code q∈pts m u v:=by
  have hs:=h.grid q hq
  rw [hm,hu,hv] at hs
  have hc:rV (coord (code q) 0) (coord (code q) 1)=true:=
    (aTE q 0 1).trans hs.2
  unfold pts base
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (dTQ q),?_⟩
    rw [hc,aTl,aTm,Y9 hs.1.1]
    rfl
  · rw [admits,aTl,aTm,cDy,Y9 hs.1.2.1,Y9 hs.1.2.2]
    rfl
private lemma Lz {T:Finset Gq} {a b:Fin 3} {i:Nat}
    (hi:i< 15) (hb: (b9 T a b).testBit i=true) :
    ∃ q∈T,adC (code q) a.val b.val i=true:=by
  obtain ⟨c,d,hne,he⟩ :=a5W ⟨i,hi⟩
  have had:dD.adjacent (b9 T a b) c d=true:=
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne,by simpa [he] using hb⟩
  obtain ⟨_,hw|hw⟩ :=(gP T a b c d).mp had
  · obtain ⟨q,hq,hc,hd⟩ :=hw
    refine ⟨q,hq,?_⟩
    have hval:c.val ≠ d.val:=fun hh=>hne (Fin.ext hh)
    have hE:edge c.val d.val=i:=he
    simp [adC,sO,hc,hd,hval,hE]
  · obtain ⟨q,hq,hd,hc⟩ :=hw
    refine ⟨q,hq,?_⟩
    have hval:d.val ≠ c.val:=fun hh=>hne (Fin.ext hh).symm
    have hE:edge d.val c.val=i:=by
      change edge c.val d.val=i at he
      simpa only [edge,min_comm d.val c.val,max_comm d.val c.val] using he
    simp [adC,sO,hc,hd,hval,hE]
private lemma ai1 {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (h:gT μ s {0,1,5} true p) {t:Nat} (ht:t< 18) :
    ∃ q∈support p,hit t (code q)=true:=by
  let a:Fin 3:= ⟨t/6,by omega⟩
  let i:Fin 6:= ⟨ZA t 6,Z7 _ (by decide)⟩
  have hm: 0< mass p (fun q=>decide (q a=i)):=by rw [h.uniform]; norm_num
  obtain ⟨q,hq,hqi⟩ :=(Yb p (fun q=>decide (q a=i))).mp hm
  have he:q a=i:=of_decide_eq_true hqi
  refine ⟨q,hq,?_⟩
  have he' :=sO q a
  rw [he] at he'
  simp only [hit,iF.hit,show t< 63 by omega,ht,ite_true]
  exact beq_iff_eq.mpr he'
lemma a0H {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (h:gT μ s {0,1,5} true p) {m u v:Nat}
    (hm:b9 s 0 1=m) (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v) {t:Nat} (ht:required m u v t=true) :
    ∃ q∈support p,hit t (code q)=true:=by
  by_cases h0:t< 18
  · exact ai1 h h0
  by_cases h1:t< 33
  · have hb:m.testBit (t-18)=true:=by simpa [required,h0,h1] using ht
    have hm' :b9 (support p) 0 1=m:=h.pairMask01.symm.trans hm
    rw [← hm'] at hb
    obtain ⟨q,hq,he⟩ :=Lz (T:=support p) (a:=0) (b:=1) (by omega) hb
    exact ⟨q,hq,by simpa [hit,iF.hit,h0,h1,show t< 63 by omega] using he⟩
  by_cases h2:t< 48
  · have hb:u.testBit (t-33)=true:=by simpa [required,h0,h1,h2] using ht
    rw [← hu] at hb
    obtain ⟨q,hq,he⟩ :=Lz (T:=support p) (a:=0) (b:=2) (by omega) hb
    exact ⟨q,hq,by simpa [hit,iF.hit,h0,h1,h2,show t< 63 by omega] using he⟩
  by_cases h3:t< 63
  · have hb:v.testBit (t-48)=true:=by simpa [required,h0,h1,h2,h3] using ht
    rw [← hv] at hb
    obtain ⟨q,hq,he⟩ :=Lz (T:=support p) (a:=1) (b:=2) (by omega) hb
    exact ⟨q,hq,by simpa [hit,iF.hit,h0,h1,h2,h3] using he⟩
  have hlast:t=63∨t=64:=by
    simpa [required,h0,h1,h2,h3,Bool.or_eq_true,beq_iff_eq] using ht
  rcases hlast with rfl|rfl
  · obtain ⟨q,hq,hyes⟩ :=h.agree
    refine ⟨q,hq,?_⟩
    have hc:rV (coord (code q) 0) (coord (code q) 2)=true:=
      (aTE q 0 2).trans hyes
    simpa [hit] using hc
  · obtain ⟨q,hq,hno⟩ :=h.disagree
    refine ⟨q,hq,?_⟩
    have hc:rV (coord (code q) 0) (coord (code q) 2)=false:=
      (aTE q 0 2).trans hno
    simp [hit,hc]
private def M7 (i:Fin 15):Fin 6 × Fin 6:=
  let k:=a8B[i.val]?.getD 1
  (⟨ZA (k/6) 6,Z7 _ (by decide)⟩,⟨ZA k 6,Z7 _ (by decide)⟩)
private lemma aAe (i:Fin 15) :
    (M7 i).1< (M7 i).2∧dD.jB (M7 i).1 (M7 i).2=i.val:=by
  decide +kernel +revert
private lemma Nh (i j:Fin 15)
    (h:a7X i.val &&& a7X j.val=0) :
    Disjoint (bY.colors (M7 i)) (bY.colors (M7 j)):=by
  decide +kernel +revert
lemma a5P {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (h:gT μ s {0,1,5} true p) {m u v:Nat}
    (hm:b9 s 0 1=m) (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v) (i j:Nat) (hi:i< 15) (hj:j< 15)
    (hU:u.testBit i=true) (hV:v.testBit j=true):clashes m i j=false:=by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨hd,hc⟩ :=Bool.and_eq_true_iff.mp hc
  obtain ⟨k,hk,hk'⟩ :=List.any_eq_true.mp hc
  obtain ⟨hM,hk''⟩ :=Bool.and_eq_true_iff.mp hk'
  have hk0:=List.mem_range.mp hk
  let a:=M7 ⟨i,hi⟩
  let b:=M7 ⟨j,hj⟩
  let c:=M7 ⟨k,hk0⟩
  have ha:a.1< a.2∧dD.jB a.1 a.2=i:=aAe ⟨i,hi⟩
  have hb:b.1< b.2∧dD.jB b.1 b.2=j:=aAe ⟨j,hj⟩
  have hc0:c.1< c.2∧dD.jB c.1 c.2=k:=aAe ⟨k,hk0⟩
  have hab:Disjoint (bY.colors a) (bY.colors b):=
    Nh ⟨i,hi⟩ ⟨j,hj⟩ (beq_iff_eq.mp hd)
  have hkc:a7X k &&& (a7X i ||| a7X j)=0:=beq_iff_eq.mp hk''
  have hxy {x y z:Nat} (h:x &&& (y ||| z)=0) :
      x &&& y=0∧x &&& z=0:=by
    have h0 : ∀ t,(x.testBit t && (y.testBit t || z.testBit t))=false:=by
      intro t
      have ht:=congrArg (fun n:Nat=>n.testBit t) h
      simpa only [Z9,Nat.testBit_or,Z8] using ht
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro t <;>
      rw [Z9,Z8] <;>
      have ht:=h0 t <;>
      cases hx:x.testBit t <;> cases hy:y.testBit t <;> cases hz:z.testBit t <;> simp_all
  have hac:Disjoint (bY.colors a) (bY.colors c):=
    (Nh ⟨k,hk0⟩ ⟨i,hi⟩ (hxy hkc).1).symm
  have hbc:Disjoint (bY.colors b) (bY.colors c):=
    (Nh ⟨k,hk0⟩ ⟨j,hj⟩ (hxy hkc).2).symm
  apply Md h.triangle ha.1 hb.1 hc0.1 _ _ _ ⟨hab,hac,hbc⟩
  · simp [dD.adjacent,hu,ne_of_lt ha.1,ha.2,hU]
  · simp [dD.adjacent,hv,ne_of_lt hb.1,hb.2,hV]
  · simp [dD.adjacent,← h.pairMask01,hm,ne_of_lt hc0.1,hc0.2,hM]
lemma aj7 {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (h:gT μ s {0,1,5} true p) {caps m u v:Nat}
    (hm:b9 s 0 1=m) (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v) (hcap:caps.testBit v=true) :
    (∀ j,v.testBit j=true→(nS m u).testBit j=true)∧
      BU caps m u v (groups m u)=true:=by
  apply Xk (hm ▸ gJ s 0 1)
    (hu ▸ gJ (support p) 0 2) (hv ▸ gJ (support p) 1 2) hcap
  · intro t ht
    obtain ⟨q,hq,hq'⟩ :=a0H h hm hu hv ht
    exact ⟨code q,aKZ h hm hu hv q hq,hq'⟩
  · exact a5P h hm hu hv
lemma aw7 {x:Gq→ℝ} {mass0: ℝ}
    (hm: 0< mass0) (hx : ∀ q,0≤x q) (hun:EZ x mass0)
    {ps:List Nat} {batch:List (Nat × Nat)}
    (had : ∀ q,0< x q→ code q∈ps)
    (hok:c1q ps batch=true) :
    ∀ q,0< x q→ code q∈dtr ps batch:=by
  intro q hq
  apply List.mem_filter.mpr
  refine ⟨had q hq,?_⟩
  by_cases removed:batch.any (fun z=>z.1 == code q)=true
  · obtain ⟨z,hz,he⟩ :=List.any_eq_true.mp removed
    have hcut:=List.all_eq_true.mp hok z hz
    rw [beq_iff_eq.mp he] at hcut
    exact False.elim (ayH hm hx hun had q hq hcut)
  · cases he:batch.any (fun z=>z.1 == code q)
    · rfl
    · exact False.elim (removed he)
lemma aaV {μ:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT μ s {0,1,5} true p)
    {m u v t:Nat} {c₁ c₂:List (Nat × Nat)}
    (hm:b9 s 0 1=m) (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (reject:c3e m u v t c₁ c₂=true):False:=by
  have hpos: 0< (1 / 6: ℝ):=by norm_num
  have hnonneg : ∀ q:Gq,0≤(p q: ℝ):=fun q=>(p q).2.1
  have hun:EZ (fun q:Gq=>(p q: ℝ)) (1/6):=by
    intro a i
    simpa only [mass,Finset.sum_filter,decide_eq_true_eq] using entry.uniform a i
  have had : ∀ q:Gq,0< (p q: ℝ)→ code q∈pts m u v:=
    fun q hq=>aKZ entry hm hu hv q (mem_support.mpr hq)
  simp only [c3e,Z5] at reject
  obtain ⟨⟨⟨ht,h₁⟩,h₂⟩,hno⟩ :=reject
  have had₁:=aw7 hpos hnonneg hun had h₁
  have had₂:=aw7 hpos hnonneg hun had₁ h₂
  obtain ⟨q,hq,hh⟩ :=a0H entry hm hu hv ht
  have hzero:=List.all_eq_true.mp hno (code q) (had₂ q (mem_support.mp hq))
  simp only [hh,Z6] at hzero
  exact Z4 hzero
end f7
end
end
end
end
end
section
open Bool renaming and_self → Z4
open Equiv renaming Perm → Z5, refl → Z6
open Fin renaming snoc → Z7, snoc_castSucc → Z8, snoc_last → Z9
open List renaming range' → ZA, range → ZB, all_append → ZC, finRange → Zz0
open cP.Rule renaming linkPos → zLP, noRainbow → zNR, matchPos → zMP, matchWitness → zMW, balanceCut → zBC
open aY renaming paletteRows → zPR

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open bY eD eW d5
open cP bF BK

end
section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9
inductive wI (g:Data)
  | coord (a:Fin 3) (c:Col)
  | edge (a b:Fin 3) (e:Fin 15)
  | diagonal (i:Fin g.pts.length)
def wI.clause {g:Data}:wI g→bF.Clause
  | .coord a c=>((Zz0 g.pts.length).filter (fun i=>triple g i a == c)).map
      (fun i:Fin g.pts.length=>(cP.base i.val,true))
  | .edge a b e=>((Zz0 g.pts.length).filter
      (fun i=>sP (triple g i a).val (triple g i b).val == e.val)).map
      (fun i:Fin g.pts.length=>(cP.base i.val,true))
  | .diagonal i=> [(cP.base i,true)]
def wI.ok {g:Data} (d k:Col):wI g→Bool
  | .coord _ _=>true
  | .edge a b e=>decide (a< b) && cP.JO g a b e
  | .diagonal i=>decide (triple g i 0=d∧triple g i 1=d∧triple g i 2=k)
lemma ab6 {g:Data} {p:Profile 3} {d k:Col}
    (uniform : ∀ (a:Fin 3) (i:Col),mass p (fun q=>decide (q a=i))=1/6)
    (diag:Z7 ![d,d] k∈support p) (shape:Shape g (support p))
    (r:wI g) (good:r.ok d k=true) :
    bF.pU (mJ g (support p)) r.clause:=by
  have add {i:Fin g.pts.length} (hi:triple g i∈support p)
      {f:Fin g.pts.length→Bool} (hf:f i=true) :
      bF.pU (mJ g (support p))
        (((Zz0 g.pts.length).filter f).map (fun j:Fin g.pts.length=>(cP.base j.val,true))):=
    ⟨(cP.base i,true),List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp,hf⟩,rfl⟩,
      (w8 g (support p) i).2 hi⟩
  cases r with
  | coord a c=>
    have hc: (0: ℝ)< mass p (fun q=>decide (q a=c)):=by rw [uniform]; norm_num
    change (0: ℝ) < ∑ q∈Finset.univ.filter (fun q:Words 3=>decide (q a=c)),(p q: ℝ) at hc
    obtain ⟨q,hq,hn⟩ :=(Finset.sum_pos_iff_of_nonneg (fun q _=>(p q).2.1)).mp hc
    obtain ⟨i,rfl⟩ :=shape.cells q (mem_support.mpr hn)
    exact add (mem_support.mpr hn) (by simpa using (Finset.mem_filter.mp hq).2)
  | edge a b e=>
    obtain ⟨hab,he⟩ :=Bool.and_eq_true_iff.mp good
    obtain ⟨q,hq,kq⟩ :=shape.edges a b (of_decide_eq_true hab) e he
    obtain ⟨i,rfl⟩ :=shape.cells q hq
    exact add hq (beq_iff_eq.mpr kq)
  | diagonal i=>
    obtain ⟨h0,h1,h2⟩ :=of_decide_eq_true good
    have eq:triple g i=Z7 ![d,d] k:=by
      funext j
      have hj : ∀ a:Fin 3,a=0∨a=1∨a=2:=by decide
      rcases hj j with rfl | rfl | rfl
      · change triple g i 0= @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (0:Fin 2).castSucc
        rw [Z8]
        exact h0
      · change triple g i 1= @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (1:Fin 2).castSucc
        rw [Z8]
        exact h1
      · change triple g i 2= @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (Fin.last 2)
        rw [Z9]
        exact h2
    exact ⟨(cP.base i,true),by simp [wI.clause],
      (w8 g (support p) i).2 (eq.symm ▸ diag)⟩
lemma alz {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (hc:iE μ jg) {S:Finset (Words 3)}
    (live:c7 μ 3 {p | support p=S} ≠ 0)
    {g:Data} {L:QW} (tags:ajm g L) (source:L.source= .free)
    {i:Fin g.pts.length} (hit:triple g i∈S)
    (realize : ∀ p:Profile 4,iW (support p) S→
      og μ jG.keyOf (jG.tracked jg blank) p→
      bF.Sat (kB g (support p) (tD g).roles) L.inner) :
    Models (mJ g S) L:=by
  intro _
  obtain ⟨p,exts,_,good⟩ :=Jh laws (K8 hc) live hit (0:Col)
  refine ⟨kB g (support p) (tD g).roles,realize p exts good,
    a5F exts tags,?_⟩
  intro l h
  simp [source,Source.extra] at h
end aY
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4 jG
open nD
inductive a17 (g:Data)
  | positive (r:wI g)
  | regular (r:a8T g)
  | lateForbidden (a:Fin 3) (es:List (Fin 15))
  | lateTwo (i j:Fin g.pts.length) (l k:Col)
def a17.clause {g:Data}:a17 g→bF.Clause
  | .positive h=>h.clause
  | .regular h=>h.clause
  | .lateForbidden a es=>axk g a es
  | .lateTwo i j l k=> [(foot g i l,false),(foot g j k,false)]
def a17.ok {g:Data} (d k:Col):a17 g→Bool
  | .positive h=>h.ok d k
  | .regular h=>h.ok
  | .lateForbidden _ es=> !(kN.testBit (dW (es.map Fin.val)))
  | .lateTwo i j l k=> !(kN.testBit (footprint (Z7 (triple g i) l)
      (Z7 (triple g j) k)))
lemma wI.eAC {g:Data} (r:wI g)
    {t:Lit} (ht:t∈r.clause) : ∃ i:Fin g.pts.length,t.1=base i:=by
  cases r with
  | coord a c=>
    obtain ⟨i,_,rfl⟩ :=List.mem_map.mp ht
    exact ⟨i,rfl⟩
  | edge a b e=>
    obtain ⟨i,_,rfl⟩ :=List.mem_map.mp ht
    exact ⟨i,rfl⟩
  | diagonal i=>
    have hx:t=(base i,true):=List.mem_singleton.mp ht
    exact ⟨i,congrArg Prod.fst hx⟩
private lemma e94 {m:Nat} (h:kN.testBit m=false):m ∉ jg:=
  fun e=>Bool.false_ne_true (h.symm.trans (cCr e))
lemma a17.sound {g:Data} {r:a17 g}
    {p:Profile 3} {q:Profile 4} {μ:Dist} {d k:Col}
    (uniform : ∀ (a:Fin 3) (i:Col),mass p (fun w=>decide (w a=i))=1/6)
    (diag:Z7 ![d,d] k∈support p) (shape:Shape g (support p))
    (exts:iW (support q) (support p))
    (acc:og μ keyOf (tracked jg blank) q)
    (ok:r.ok d k=true) :
    bF.pU (kB g (support q) (tD g).roles) r.clause:=by
  cases r with
  | positive h=>
    obtain ⟨t,ht,hs⟩ :=ab6 uniform diag shape h ok
    obtain ⟨i,hi⟩ :=h.eAC ht
    refine ⟨t,ht,?_⟩
    change kB g (support q) (tD g).roles t.1=t.2
    change mJ g (support p) t.1=t.2 at hs
    rw [hi,a5u exts i,← hi]
    exact hs
  | regular h=>exact dDH shape exts acc h ok
  | lateForbidden a es=>
    exact WT (R:=(tD g).roles) a es (r8 _)
      (QD acc a) (e94 (by simpa [a17.ok] using ok))
      (fun e _=>(tD g).link a e)
  | lateTwo i j l k=>
    exact a67 (Dm (r8 _) acc)
      i j l k (by rw [BW i l ((tD g).foot i l)]; exact id)
      (by rw [BW j k ((tD g).foot j k)]; exact id)
      (e94 (by simpa [a17.ok] using ok))
def field (code i:Nat):Nat:=Nat.mod (Nat.shiftRight code (4+8*i)) 256
def axH (n k:Nat):Option (Fin n):=if h:k< n then some ⟨k,h⟩ else none
def ays (g:Data) (code:Nat):Option (a17 g):=
  let a:=field code 0
  let b:=field code 1
  let c:=field code 2
  let d:=field code 3
  let e:=field code 4
  match Nat.mod code 16 with
  | 0=>some (.regular (.base (.low (.project a))))
  | 1=>do return .regular (.footBase (← axH g.pts.length a) (← axH 6 b))
  | 2=>some (.regular (.base (.low (.linkPos a b c))))
  | 3=>do
    let i ← axH 3 a
    let bits:=(Zz0 15).filter (fun i=>(b+256*c).testBit i.val)
    return .lateForbidden i bits
  | 4=>some (.regular (.base (.low (.noRainbow a b c d))))
  | 5=>do
    let i ← axH g.pts.length a
    let j ← axH g.pts.length b
    let l ← axH 6 c
    let k ← axH 6 d
    return .lateTwo i j l k
  | 6=>some (.regular (.base (.low (.colored a))))
  | 7=>some (.regular (.base (.low (.matchWitness a b c))))
  | 8=>some (.regular (.base (.low (.matchPos a b c))))
  | 9=>some (.regular (.base (.low (.balanceCut a b c d e))))
  | 10=>do return .regular (.base (.mix (← axH 3 a) (← axH 10 b) (c == 1)))
  | 11=>do return .positive (.coord (← axH 3 a) (← axH 6 b))
  | 12=>do return .positive (.edge (← axH 3 a) (← axH 3 b) (← axH 15 c))
  | 13=>do return .positive (.diagonal (← axH g.pts.length a))
  | _=>none
def dta (g:Data) (d k:Col) (code:Nat) (target:bF.Clause):Bool:=
  match ays g code with
  | none=>false
  | some row=>row.ok d k && row.clause.all (fun l=>decide (l∈target))
def aV5 (g:Data) (d k:Col) (code:Nat) (target:bF.Clause):Bool:=
  match ays g code with
  | some (.positive row)=>row.ok d k && row.clause.all (fun l=>decide (l∈target))
  | _=>false
lemma aAz {g:Data} {p:Profile 3} {d k:Col}
    (uniform : ∀ (a:Fin 3) (i:Col),mass p (fun w=>decide (w a=i))=1/6)
    (diag:Z7 ![d,d] k∈support p) (shape:Shape g (support p))
    {code:Nat} {target:bF.Clause}
    (good:aV5 g d k code target=true) :
    bF.pU (mJ g (support p)) target:=by
  unfold aV5 at good
  split at good
  · next row decode=>
    obtain ⟨ok,incl⟩ :=Bool.and_eq_true_iff.mp good
    obtain ⟨l,hl,hv⟩ :=ab6 uniform diag shape row ok
    exact ⟨l,of_decide_eq_true (List.all_eq_true.mp incl _ hl),hv⟩
  · contradiction
end aY
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4 jG
def j6 (g:Data):Source→Prop
  | .free=>True
  | .anchor n w=> ∃ (i:Fin g.pts.length) (l:Col),n=base i∧w=foot g i l
  | .mixed w=> ∃ (a:Fin 3) (j:Fin 10),w=(tD g).mix a j∧
      (tD g).roles ((tD g).mix a j)=some (.mixed a (Dr j))∧(Dr j).card=3
instance (g:Data) (s:Source):Decidable (j6 g s):=by
  cases s <;> unfold j6 <;> infer_instance
def f8 (g:Data) (xs:List Lit):Bool:=
  xs.all (fun l=>decide (1≤l.1∧l.1≤g.pts.length))
def bwF (g:Data) (d k:Col) (ruleIds select:Digits) (r:rW):Prop:=
  j6 g r.source∧f8 g r.rootLits=true∧
    ∀ i:Fin r.baseCount,dta g d k (ruleIds.get (select.get i)) (r.JL i)=true
instance (g:Data) (d k:Col) (ruleIds select:Digits) (r:rW) :
    Decidable (bwF g d k ruleIds select r):=by
  unfold bwF
  infer_instance
def abZ (g:Data) (d k:Col) (rootIds:Digits) (required:bF.Gh):Prop:=
  ∀ i:Fin required.length,aV5 g d k (rootIds.get i) required[i]=true
instance (g:Data) (d k:Col) (rootIds:Digits) (required:bF.Gh) :
    Decidable (abZ g d k rootIds required):=by
  unfold abZ
  infer_instance
def aOW (g:Data) (d k:Col) (ruleIds:Digits) (selects:List Digits)
    (pieces:List rW):Prop:= ∀ i:Fin pieces.length,
  bwF g d k ruleIds (selects[i.val]?.getD ⟨0,0,0⟩) pieces[i]
instance (g:Data) (d k:Col) (ruleIds:Digits) (selects:List Digits)
    (pieces:List rW):Decidable (aOW g d k ruleIds selects pieces):=by
  unfold aOW
  infer_instance
end aY
namespace aY
open Finset MeasureTheory bY eW eD dD d5
open m9 mD
def wO (e:Z5 Col) (r:Z5 (Fin 3)) :
    Z5 (Words 3) where
  toFun q a:=e (q (r a))
  invFun q a:=e.symm (q (r.symm a))
  left_inv q:=by funext a; simp
  right_inv q:=by funext a; simp
def nC (e:Z5 Col) (r:Z5 (Fin 3)) (s:Finset (Words 3)) :
    Finset (Words 3):=s.map (wO e r).toEmbedding
private lemma avR (e:Z5 Col) (r:Z5 (Fin 3))
    (s:Finset (Words 3)) (a b:Fin 3) (i j:Col) :
    (∃ q∈nC e r s,q a=i∧q b=j) ↔
      ∃ q∈s,q (r a)=e.symm i∧q (r b)=e.symm j:=by
  constructor
  · rintro ⟨q,hq,ha,hb⟩
    obtain ⟨u,hu,rfl⟩ :=Finset.mem_map.mp hq
    refine ⟨u,hu,?_,?_⟩
    · simpa [wO] using congrArg e.symm ha
    · simpa [wO] using congrArg e.symm hb
  · rintro ⟨q,hq,ha,hb⟩
    exact ⟨wO e r q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,
      by simpa [wO] using congrArg e ha,
      by simpa [wO] using congrArg e hb⟩
lemma EK (e:Z5 Col) (r:Z5 (Fin 3))
    (s:Finset (Words 3)) (a b:Fin 3) (n:Nat) (hn:n< 2^15)
    (hr:Renames (b9 s (r a) (r b)) n e) :
    b9 (nC e r s) a b=n:=by
  apply yI (gJ _ _ _) hn
  intro i j
  have h:adjacent (b9 (nC e r s) a b) i j =
      adjacent (b9 s (r a) (r b)) (e.symm i) (e.symm j):=by
    apply Bool.eq_iff_iff.mpr
    simp only [gP,BZ,avR,e.symm.injective.ne_iff]
  exact h.trans (by simpa using hr.2.2 (e.symm i) (e.symm j))
private def wM (r:Z5 (Fin 3)) (p:Profile 3):Profile 3:=
  fun q=>p (q ∘ r.symm)
def alH (e:Z5 Col) (r:Z5 (Fin 3)) (p:Profile 3):Profile 3:=
  j7 e 3 (wM r p)
lemma aVn (e:Z5 Col) (r:Z5 (Fin 3)) (p:Profile 3) :
    support (alH e r p)=nC e r (support p):=by
  ext q
  constructor
  · intro h
    simp only [nC,Finset.mem_map]
    refine ⟨(wO e r).symm q,mem_support.mpr ?_,by simp⟩
    have hh:=mem_support.mp h
    change (0: ℝ)< (p ((wO e r).symm q): ℝ) at hh
    exact hh
  · intro h
    obtain ⟨u,hu,rfl⟩ :=Finset.mem_map.mp h
    apply mem_support.mpr
    change (0: ℝ)< (p ((wO e r).symm (wO e r u)): ℝ)
    simpa only [Equiv.symm_apply_apply] using mem_support.mp hu
private def aAB (r:Z5 (Fin 3)):Profile 3 ≃ᵐ Profile 3 where
  toFun:=wM r
  invFun:=wM r.symm
  left_inv p:=by funext q; simp [wM,Function.comp_def]
  right_inv p:=by funext q; simp [wM,Function.comp_def]
  measurable_toFun:=Measurable.of_eval fun q=>measurable_pi_apply (q ∘ r.symm)
  measurable_invFun:=Measurable.of_eval fun q=>measurable_pi_apply (q ∘ r)
lemma aLM {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (e:Z5 Col) (r:Z5 (Fin 3)) {s:Finset (Words 3)}
    (live:c7 μ 3 {p | support p=s} ≠ 0) :
    c7 (l6 e μ) 3 {p | support p=nC e r s} ≠ 0:=by
  let e0:Z5 Col:=Z6 _
  have hrow:c7 μ 3 {p | support p=nC e0 r s} ≠ 0:=by
    rw [← laws.permute 3 r]
    change ((c7 μ 3).map (aAB r)) _ ≠ 0
    rw [(aAB r).map_apply]
    intro h
    apply live
    apply measure_mono_null _ h
    intro p hp
    change support (wM r p)=nC e0 r s
    have he : ∀ z:Profile 3,j7 e0 3 z=z:=by intro z; funext q; rfl
    change support p=s at hp
    simpa [alH,he,hp] using aVn e0 r p
  change ((c7 μ 3).map (j7 e 3)) _ ≠ 0
  apply oT e 3 _ hrow
  intro p hp
  have eq:nC e r s=(nC e0 r s).map (l5 e 3).toEmbedding:=by
    rw [nC,nC,Finset.map_map]
    apply congrArg (fun emb=>s.map emb)
    ext q a
    rfl
  exact (pC e 3 p).trans
    ((congrArg (fun t=>t.map (l5 e 3).toEmbedding) hp).trans eq.symm)
end aY
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4
open mD m9
lemma awu {g:Data} {S:Finset (Words 3)}
    (complete:gN g)
    (hm:b9 S 0 1=g.m) (hu:b9 S 0 2=g.u)
    (hv:b9 S 1 2=g.v):Shape g S:=by
  refine ⟨?_,?_⟩
  · intro q hq
    have good (a b:Fin 3) (m:Nat) (heq:b9 S a b=m) :
        ((q a == q b) || adj m (q a) (q b))=true:=by
      by_cases h:q a=q b
      · simp [h]
      · simp only [Bool.or_eq_true]
        right
        rw [← awz,← heq]
        exact (gP S a b _ _).mpr ⟨h,Or.inl ⟨q,hq,rfl,rfl⟩⟩
    have hh:abY g (q 0) (q 1) (q 2)=true:=by
      simp only [abY,Bool.and_eq_true]
      exact ⟨⟨good 0 1 _ hm,good 0 2 _ hu⟩,good 1 2 _ hv⟩
    obtain ⟨i,h0,h1,h2⟩ :=complete _ _ _ hh
    refine ⟨i,funext fun j=> ?_⟩
    have hb : ∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
    rcases hb j with rfl | rfl | rfl <;> assumption
  · intro a b hlt e he
    have mask:b9 S a b=e4 g a b:=by
      have hb : ∀ a b:Fin 3,a< b→(a=0∧b=1)∨(a=0∧b=2)∨(a=1∧b=2):=by decide
      rcases hb a b hlt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hm
      · exact hu
      · exact hv
    have ix : ∀ z:Fin 15,(picked z).1< (picked z).2∧
        jB (picked z).1 (picked z).2=z.val∧sP (picked z).1.val (picked z).2.val=z.val:=by decide
    obtain ⟨hlt',hb,hx⟩ :=ix e
    have hadj:adjacent (b9 S a b) (picked e).1 (picked e).2=true:=by
      simpa [adjacent,mask,hb,hlt'.ne,JO] using he
    rcases ((gP S a b _ _).mp hadj).2 with ⟨q,hq,h0,h1⟩ | ⟨q,hq,h0,h1⟩
    · exact ⟨q,hq,by simpa only [h0,h1] using hx⟩
    · exact ⟨q,hq,by simpa only [h0,h1,sP,min_comm,max_comm] using hx⟩
lemma a5Q {n:Nat} (S:Finset (Words n)) (a b:Fin n) :
    b9 S a b=b9 S b a:=by
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [gP,gP]
  constructor <;> rintro ⟨h,⟨q,hq,ha,hb⟩ | ⟨q,hq,ha,hb⟩⟩
  · exact ⟨h,Or.inr ⟨q,hq,hb,ha⟩⟩
  · exact ⟨h,Or.inl ⟨q,hq,hb,ha⟩⟩
  · exact ⟨h,Or.inr ⟨q,hq,hb,ha⟩⟩
  · exact ⟨h,Or.inl ⟨q,hq,hb,ha⟩⟩
def kZ (flip:Bool):Z5 (Fin 3):=
  if flip then Equiv.swap 0 1 else Z6 _
lemma aHt (e:Z5 Col) (flip:Bool) {d k:Col}
    (hd:e d=d) (hk:e k=k) :
    wO e (kZ flip) (Z7 ![d,d] k)=Z7 ![d,d] k:=by
  let w:Words 3:=Z7 ![d,d] k
  have w0:w 0=d:=by
    change @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (0:Fin 2).castSucc=d
    rw [Z8]; rfl
  have w1:w 1=d:=by
    change @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (1:Fin 2).castSucc=d
    rw [Z8]; rfl
  have w2:w 2=k:=by
    change @Z7 2 (fun _=>Col) (![d,d]:Words 2) k (Fin.last 2)=k
    exact Z9 _ _
  change wO e (kZ flip) w=w
  funext i
  have all : ∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
  rcases all i with rfl | rfl | rfl <;> cases flip <;>
    simp [wO,kZ,Equiv.swap_apply_def,w0,w1,w2,hd,hk]
end aY
end
section
namespace aY
def axw:List (Nat × Nat):=(aV.pairs 15 15 116 0x152530083854c021525200c54948020e15100c385440280cd0d2a021434a80050c2a03342d280850b4a00142928695019a16940660695019816940660695010c16940438695010a16940420695010816940421525008c3854023061d001c14b4007061d001814b40061525000c38540030725000c1c54003061d000c1854003052d000c14940038615000a1494002152500083854002072500081c54002061d00081854002052d0008149400298042a4a4018a9290042a4a0118a9280062a4a0010a9210462a484018a9200462a480018a921524208c549080398041c2a201870a88041c2a011870a80061c2a001070a08461c28201870a00461c28001870a0e14108c385040380060e4a001039200060e4a001838a80040e28001838a80cc0d2a021834a80840d28021834a800e0c3a003030e80060c3a001030e000e0c38001830e80060c2a001030a00060c2a03302d280860b4a02102d200860b4a0038296800c0a5a001829680040a58003829600060a5a001829280040a4800182920694010c16900431524008c3850023061c001c14b00071524000c38500030724000c1c50003061c000c1850003052c000c1490003)
def ayb:List cZ:=zPR 19 0x160de281bc50378a06f440df481bc58378b06f [0x1cb95f4b9372685c99a,0x1c99e327a572685c99a,0x7b8637145b110b6110630e8b6000de0acde0ac63088de000b6a699a9bac,0x838de7e0b60e85b0885ba696a9bac,0x5863a69a66bac,0x72059a696a6bac,0x72079a69aaabac,0x25772f599a72631c993]
lemma bxN:ayb.all (evaluate 920 0 2)=true:=XJ
def aye:List cZ:= [
  aD 47 1 3 1 0x27872735ac72631c993,
  jV 47 1 2 1 0x994542e9aa78d75,
  aD 47 1 2 1 0xba7c6baa78d75,
  aD 47 1 2 1 0x9704aea9a75d75,
  aD 47 1 2 1 0x9f82ea7aa75d75,
  jV 47 1 2 1 0x994546ea69b5d75,
  aD 47 1 2 1 0xba7e9ba9b5d75,
  aD 47 1 2 2 0x128b02c04ae9a6b5d75
]
lemma bxO:aye.all (evaluate 920 0 2)=true:=XJ
def ayf:List cZ:= [
  aD 47 1 2 2 0xb8d63582e6ba6b5d75,
  aD 47 1 2 4 0x84a789e2127f25795dfceba6b5d75,
  aD 47 1 2 1 0x9684ae9a9b2d75,
  aD 47 1 2 1 0x9f02e6ba9b2d75,
  aD 47 1 2 2 0x766207560aeba9b8a75,
  aD 47 1 2 1 0x9c04ae9a6b2a75,
  aD 47 1 2 1 0x91c2e6ba6b2a75,
  jV 47 1 2 1 0x994852e9a6b89b5
]
lemma bxP:ayf.all (evaluate 920 0 2)=true:=XJ
def ayg:List cZ:= [
  aD 47 1 2 1 0xba476ba6b89b5,
  aD 47 1 2 2 0x881d9829d5ebaa729b5,
  jV 47 1 2 1 0xa94026b9a6a9e29,
  aD 47 1 2 1 0xd5d16ae6a9e29,
  aD 47 1 2 1 0x28c09ace6a6d69,
  aD 47 1 2 1 0x348093ab6a6d69,
  aD 47 1 2 1 0x969d9b8eb29a69,
  aD 47 1 2 1 0x9f1d53aeb29a69
]
lemma bxQ:ayg.all (evaluate 920 0 2)=true:=XJ
def ayh:List cZ:=zPR 20 0xa06f1206fe206f2206f0a06f0906f1206f0a06f [0x7d455bac9a9a69,0x7b85573c55ea99a9a69,0x1cea1edbb6,0x24b0ea69a9a69,0x856871561e155e1129dfba69a9a69,0x12a5712a4512a6b12a1e12a1c129e8129e2129e1129de129d112882110f1110b0110ad1109410e8710ced10c941025710260101c7044b0044ac0425a04257040ac040a3020b0b9a9a9a69,0x7b83573c35a7a9a9a69,0x24d69ba9a9a69]
lemma bxR:ayh.all (evaluate 920 0 2)=true:=XJ
def ayi:List cZ:=zPR 20 0x4a06f1206fe206f2206f0a06f4a06f1206f1206f [0x805208037eba9a9a69,0x11037010a4bba9a9a69,0x855e87d61c7a21e766877661772e11764a372ca385494b8e9a9a69,0x7c835b2e9a9a69,0x7fe870d6080d5e10b9df9ae9a9a69,0xba780ba6b0ba450ba080ba060b9e40b9e20b9e10b9de0b9d10b8bd0acee0acd60acd50acca0aa870a8ed0a8ca0967809637095c7034d6034d40327c03278030d4030d2020d66ae9a9a69,0xac52008d3eae9a9a69,0x7fde47ca06792087568775601725fb754d2724d27fcca3ae9a9a69]
lemma bxS:ayi.all (evaluate 920 0 2)=true:=XJ
def ayj:List cZ:=zPR 22 0x481bc2206f1881bc1206f0881bc6206f0241be0206f [0x82a1e865e8881e1865de865d1864d380cdc764dc80c52764527f03f72c3f11c0a8820880de4829e180dde80dd180ca4864a2754a2864377543784828724280c00a8660a84a3784a60149e211e4511e7011de211cf111ca211c8e11cd311cc811c370fa370f9c80f8d3024d3024520003f80e207f2607f2370dde20c26b0c2470c1e20c0ee0c0dc0c0c80c0a40c08e0c05209e6009dc809ca4024a40243700028bae9a9a69,0x83b5b7b6,0x12a8712a4212a37128f11288f110ac10e4a10cf1044f1044a30425c040f1b9a6a9a69,0xe8d3044a4044dc044d0bba6a9a69,0x8564a854f1b8e6a9a69,0xba870ba680ba600b8ee0b8c90acd40aa6d0a8ee034ee034d20327e030ee6ae6a9a69,0x88a4034d3034a203498eae6a9a69,0x7fe6d7fcee3ae6a9a69]
lemma bxT:ayj.all (evaluate 920 0 2)=true:=XJ
def ayk:List cZ:= [
  aD 47 1 2 8 0x865e180de18663711e370445280e600c26003437bae6a9a69,
  jV 47 1 2 1 0xa94027ba63a9a69,
  aD 47 1 2 1 0xd5d29ae3a9a69,
  aD 47 1 2 2 0x73c762e009bacba9a69,
  aD 47 1 2 2 0x1d9d21ce60ba6ba9a69,
  aD 47 1 2 1 0x190ed69aba9a69,
  aD 47 1 2 1 0x2e5cfb8eba9a69,
  aD 47 1 2 2 0x73c6b38009b2eba9a69
]
lemma bxU:ayk.all (evaluate 920 0 2)=true:=XJ
def ayl:List cZ:=zPR 17 0x9037c81bf40dfa06f5837ac1bd40df206f [0x1add21a6379aeba9a69,0x385cf3aeba9a69,0x1e21dac8e49568e4723,0x1e21adc9649568e4723,0x2b44a720402b009baca66a69,0x788557b84a7484aea9a66a69,0x155ed155ceba6a66a69,0x7c04a7b44ae9aa66a69]
lemma bxV:ayl.all (evaluate 920 0 2)=true:=XJ
def aym:List cZ:= [
  jV 47 1 2 1 0xa94032b9aa66a69,
  aD 47 1 2 3 0x788357b82e7482ea7aa66a69,
  aD 47 1 2 2 0x7c02e7b42e6baa66a69,
  aD 47 1 2 2 0x7b8477b830ebaa66a69,
  aD 47 1 2 2 0x543000427bbaa66a69,
  aD 47 1 2 10 0x2c1d92b5cf2b1d92b1cf871d990c4a9a44a28c4a2384a2344ab8ea66a69,
  aD 47 1 2 3 0x3542e7202535009b2ea66a69,
  aD 47 1 2 2 0xd5ed0d5ce9aea66a69
]
lemma bxW:aym.all (evaluate 920 0 2)=true:=XJ
def anF:List cZ:=zPR 21 0x90379c81bcd40de6a06fa90379481bc240de0a06f [0xd5d56aea66a69,0x54470043eeaea66a69,0x359d5355cf351d5351cf819d59a42e90c2e3482e3202e31c2e3aea66a69,0x845fc7d61934e1234dc5149f5149ee05852058477ee127ca03291fc291c50ddf20ddee058370583082a15881f5881ed881ce95c5e2085e820529284790c47828477d4470a03e37009881ff829f2829ed829ce9e05c2f45c878379b4309a430880307c8300fc2728809baea66a69,0x2c1cf28dcf9284a9a04a9804a85c4a3b44a2b04a2504a844402b4112c0102b409b8e6a6a69,0x359cf349cf9b42e9082e8dc2e8042e3b42e3502e3282e7ec253540d3580c354093ae6a6a69,0x371cf289cf9fa199f2199e2199c2198445e7205e9720396a0395e0391e037ec5c7205cbae6a6a69,0x110a310c8eb9a8e6a69]
lemma bet:anF.all (evaluate 920 0 2)=true:=XJ
def anG:List cZ:= [
  aD 47 1 2 2 0xacd20a8c86ae8e6a69,
  jV 47 1 2 1 0xa94126b9a2e6a69,
  aD 47 1 2 1 0xd6016ae2e6a69,
  aD 47 1 2 1 0x73876ea9ae6a69,
  aD 47 1 2 1 0x7386ba7aae6a69,
  aD 47 1 2 4 0x978739747371c732e409bacaaaa69,
  aD 47 1 2 3 0x7c0767207371073ea9aaaa69,
  aD 47 1 1 1 0x226a12dff6
]
lemma beu:anG.all (evaluate 920 0 2)=true:=XJ
def anH:List cZ:=zPR 18 0x481bd206f881bd206f881bda06f881bd206f [0x1ce371ce36ba6aaaa69,0x7b4767847677c7671473e9aaaaa69,0x7c06b7206971069a7aaaaa69,0x7b46b7846b77c6b714696baaaaa69,0x7b87674476b8eaaaa69,0x8d8698d46971c6938409b2eaaaa69,0x1a6601a65e9aeaaaa69,0x7b86b7446b3aeaaaa69]
lemma bev:anH.all (evaluate 920 0 2)=true:=XJ
def anI:List cZ:= [
  jV 47 1 2 1 0xa94066ba6a6ea69,
  aD 47 1 2 1 0xd5f09aea6ea69,
  aD 47 1 2 1 0x1e400a69aaaf69,
  aD 47 1 3 1 0x59006552a8e48e6723,
  aD 47 1 3 1 0x1fc28e58ac8e48e6723,
  aD 47 1 3 1 0x212349592c8e48e6723,
  aD 47 1 3 1 0x6302a54ac5648e6723,
  aD 47 1 3 1 0x63081592a91c726723
]
lemma bew:anI.all (evaluate 920 0 2)=true:=XJ
def anJ:List cZ:=zPR 16 0xa06fa06fb06fb06fb06fb06fb06fb06f [0x5b002552a724726723,0x21e0c2592a724726723,0x20811e552c724726723,0x79006552a924926723,0x792f1592a924926723,0x7920654ac924926723,0x40ad7cb6a99a9,0x30d52df6a99a9]
lemma bex:anJ.all (evaluate 920 0 2)=true:=XJ
def anK:List cZ:= [
  aD 47 1 2 1 0x3808a3baba99a9,
  aD 47 1 2 1 0x2e0c0e8eba99a9,
  aD 47 1 2 1 0xddedbbaa669a9,
  aD 47 1 2 1 0x78452afaa669a9,
  jV 47 1 2 1 0xa54062eaea669a9,
  aD 47 1 2 1 0x78437eaba669a9,
  jV 47 1 2 1 0x894406b9a9a96a9,
  aD 47 1 2 1 0x714a3ada9a96a9
]
lemma bey:anK.all (evaluate 920 0 2)=true:=XJ
def anL:List cZ:=zPR 17 0x9037c81bd40dea06f5037a81bd40dea06f [0x7143fafa9a96a9,0x96606ae9a96a9,0x883faee9a96a9,0x714d26ab9a96a9,0x71428eab9a96a9,0xe828bab9a96a9,0x40a40103f7ee6a96a9,0x30d300828b9f6a96a9]
lemma bez:anL.all (evaluate 920 0 2)=true:=XJ
def anM:List cZ:=zPR 16 0xb06fb06fa06fa06fa06fa06fa06fa06f [0x714b8adaea96a9,0x714e06abea96a9,0x1ba84ba6ba96a9,0x1a2849aeba96a9,0x73c52afa8e96a9,0x73c37eab8e96a9,0x1d214a4b6436c8dc923,0x1d20dec92536c8dc923]
lemma beA:anM.all (evaluate 920 0 2)=true:=XJ
def anN:List cZ:=zPR 19 0x140dfe81bc50378a06f140de2c1bc58378a06f [0x190e799aae66a9,0x201881db2c33471c923,0x21782a58ed33471c923,0x714b9adaaaa6a9,0x714e16abaaa6a9,0x83828eaa9a9aa9,0x17a3717a60179c7178a380e1e80e1c0c25a0c2570c21c0c1e10c1de09e5709e3709e1109dc7baa9a9aa9,0x7e03faba9a9aa9]
lemma beB:anN.all (evaluate 920 0 2)=true:=XJ
def anO:List cZ:=zPR 19 0x140de281bc50379a06f240de681bc9037fa06f [0x1726017237171c7170d2866088660611e7c11e7811e0611de111dde0fa780fa600f9fb0f9c7aae9a9aa9,0x854a2000d3eaa6a9aa9,0x80cad110a2110d3baa6a9aa9,0x7fcdc000a4aba6a9aa9,0x864d50acdc0aca4aae6a9aa9,0x85c37eaa3a9aa9,0x80452aba3a9aa9,0x45eeaaa66aa9]
lemma beC:anO.all (evaluate 920 0 2)=true:=XJ
def anP:List cZ:=zPR 18 0x281bc906f241bfa06f681bda06f281bfa06f [0x34e1534e0d34dce34dc40de150a20d0a1c4baaa66aa9,0x45cabaa66aa9,0x35047348473483e7baa66aa9,0x2b03028c3028c27e9ea66aa9,0x291ff291f7291ce291c4149ff0fdf70fdc4aaea66aa9,0x1cf2e3bffe,0x1cf381fffe,0x838d29b56a9ea9]
lemma beD:anP.all (evaluate 920 0 2)=true:=XJ
def anQ:List cZ:=zPR 18 0x881bf206f2c1bcb06f2c1bcb06f281bca06f [0x7e0a3d666a9ea9,0x78863a69e26ea9,0x1fc71e599c8e48e2b23,0x21271f392c8e48e2b23,0x1d987a5d1c7248e2b23,0x1d5822392e7248e2b23,0x8385b7e05b110de0e8de0acb6088b69a69a9ae9,0xacad0aca3088a3024de6a69a9ae9]
lemma beE:anQ.all (evaluate 920 0 2)=true:=XJ
def anR:List cZ:= [
  aD 47 1 2 4 0x110d5110d20e8d2024b699a9a9ae9,
  aD 47 1 2 1 0xacac6a66a9ae9,
  jV 47 1 2 1 0x9188c299a6a9ae9,
  aD 47 1 2 2 0x714de714b669a6a9ae9,
  aD 47 1 2 3 0x7e0de838b6748639a62e6ae9,
  aD 47 1 2 2 0x73cde73cb669a2e6ae9,
  aD 47 1 2 1 0x45b9a69abae9,
  aD 25 0 2 1 0x1fa36aaa9f6e79
]
lemma beF:anR.all (evaluate 920 0 2)=true:=XJ
def anS:List cZ:=zPR 17 0x5010280814040a020d00d680664022a01a [0x1ee5eaaa9f6e79,0x1d5e11b1e1aaaab9ab9,0x38a358a6841ee35aaaab9ab9,0x2ea5d8c2841fa5daaaab9ab9,0x5875ab9ab6ab9,0x788757adab6ab9,0x586ce6aab6ab9,0x7886cb5eab6ab9]
lemma beG:anS.all (evaluate 920 0 2)=true:=XJ
def anT:List cZ:=zPR 17 0x500ca81bd60deb06f5837ac1be40352019 [0x1ee841fa35aaa9f6ab9,0x1fa841ee5daaa9f6ab9,0x2157d7559a8e48e47a3,0x1ff7cb35aa8e48e47a3,0x4a7d5e8e48ab91d6eb,0x2e7c9c8f48ab91d6eb,0x1e684a69aaab9d,0x38a367aaaaae6d]
lemma beH:anT.all (evaluate 920 0 2)=true:=XJ
def anU:List cZ:=zPR 16 0xb06fb06fb06fa014a014a01aa019a01a [0x2ea5ea9eaaae6d,0x1ee3679eaaab6d,0x1fa5e79eaaab6d,0x389ce7aaaaaaad,0x2e9cea9eaaaaad,0x1c77f24ba391c72551c,0x1c784b472591c72551c,0x21e7666b2372472551c]
lemma beI:anU.all (evaluate 920 0 2)=true:=XJ
def anV:List cZ:= [
  aD 47 1 3 1 0x208756473572472551c,
  aD 47 1 2 1 0x24d22ee6a9d66,
  aD 47 1 2 1 0x24a3b8b6a9d66,
  jV 47 1 2 1 0xa54046bba9a9a66,
  aD 47 1 2 1 0x7b437afa9a9a66,
  aD 47 1 2 1 0xdde1eae9a9a66,
  aD 47 1 2 1 0x7b452eab9a9a66,
  aD 47 1 2 1 0x2b4107ce6a6a66
]
lemma beJ:anV.all (evaluate 920 0 2)=true:=XJ
def anW:List cZ:=zPR 17 0x9037c81be40dea06f5037a81bd40dea06f [0x3540c39f6a6a66,0x228e02faae6a66,0x300b8e8bae6a66,0x74455ada6a6ca6,0x744356ab6a6ca6,0x28c4423843adab299a6,0x3482b3202a6abb299a6,0x7b45573855ae99a99a6]
lemma beK:anW.all (evaluate 920 0 2)=true:=XJ
def anX:List cZ:=zPR 17 0xd037c81be40df206fd037a81be40dfa06f [0x155e2129ee129d2ea69a99a6,0x129f0129ede9a9a99a6,0x76455ada9a99a6,0xd5e20b9ee0b9d29ba9a99a6,0xb9f00b9ed6ba9a99a6,0x11dee0c1eeeba9a99a6,0xc01509c01afa9a99a6,0x128ad101c8024acae39a99a6]
lemma beL:anX.all (evaluate 920 0 2)=true:=XJ
def anY:List cZ:=zPR 21 0x35037d481bca40de1a06f090378281bc240de5206f [0x764b073cad764ac73cac7661c12a4312a69128a31288e1288dacb9a99a6,0x7b43573835a6b9a99a6,0x754356ab9a99a6,0x11c150f801eab9a99a6,0xb8d5095c8024d48eb9a99a6,0x754d673cd5754d473cd4756060ba690ba430b8d20b8c80b8c72eb9a99a6,0x7f211865f5848d3714d37d4527b8521481611c16849fb80df27f0a4714a47c8377b8370dc160c0168560a7d6207b62073a2017a571788214a0811e4a11e4311e0a11df50f828024dc7fe207ca0a7b60a73a0a17278170bd0de1e0c26d0c2690c2200c1f209c3f024a2aeb9a99a6,0x73cb073ca312a4a12a6812a6012a17128ed128ac1289410211044ad040b0024adacb6a99a6]
lemma beM:anY.all (evaluate 920 0 2)=true:=XJ
def anZ:List cZ:=zPR 19 0x140de241bc50378a06f140de281bf9037ea06f [0x73cd673cd20ba6d0ba420ba370ba010b8ed0b8d40b8ca095fb034d5030d6024d52eb6a99a6,0x73cdc73ca28667e8667c866788667017a11179c880e5c80e5a80e5780e47171fb171c8aeb6a99a6,0x85c55ada3a99a6,0x804356ab3a99a6,0x1d9ceea6ba99a6,0x1adce9baba99a6,0x28773b6d6d,0x2c009ea9a669a6]
lemma beN:anZ.all (evaluate 920 0 2)=true:=XJ
def ao0:List cZ:= [
  aD 47 1 2 4 0xa1e15878557845577c4aae9a669a6,
  aD 47 1 2 2 0x155ee155cfea6a669a6,
  aD 47 1 2 28 0x95c4a9144a9ac4a8784a8704a7a04a7884a7844a7784a7444a2084a3c4442c0442b44425044a1c433b4432504395c409804071c402c0112b0119681095c102b01028c102c008adaa669a6,
  aD 47 1 2 1 0x35809a7aa669a6,
  aD 47 1 2 2 0xd5ee0d5cf9baa669a6,
  aD 47 1 2 2 0x148200dc20ebaa669a6,
  aD 47 1 2 2 0xdc4429004afaa669a6,
  jV 47 1 2 1 0xa94072ae3a669a6
]
lemma beO:ao0.all (evaluate 920 0 2)=true:=XJ
def ao1:List cZ:=zPR 22 0x241be0206f1281bc0a06f0481bce206f0881bc4a06f [0x7a215871f5879e8a1dd985dd9845cb28dd928dcb25215acba669a6,0xa1dff820357843577c2ea6ba669a6,0x9e02e9ac2e9142e8202e8182e7902e7882e7842e7782e7442e2f42e3b82b3582b3542b3282ba1c2a3b42a3282a9e0258dc2571c253580d3500d9f00c9e00c3500c3480c358086aba669a6,0x1482b34c02eaba669a6,0xd5f28eba669a6,0x791ff819f2821e4a1dd5805d57edc9349d5349c9329ff2eba669a6,0x87a0a7a2197862077a197461934e1937203371d914a03149d90fdfc0fdcb0284782220792037860a77a03746032920328a19289d50de190ddd50a2120a1c90283082a198de129821278852914479c047788473c447288472384734c47320470dc478dc3e7203e34c3e34c09148090fc0088203981fc8ddfc788379ac3091c30788303b8303703032030290302383014830980277202729027290090dc090a000aeba669a6,0xed021b76d]
lemma beP:ao1.all (evaluate 920 0 2)=true:=XJ
def ao2:List cZ:=zPR 19 0x140df081bc9037a206fc40de481bd1037e206f [0xa1c4a9084a8dc4a3c44a23c4a2b044928433c4433c41128c11970103c410ada6a69a6,0x34c3a290113701134011afa6a69a6,0x92a153c615acb6a69a6,0xa1c2e9a02e9802e3b82e3242e3502b9b42a3b82a3b80d3480d9f80c3b80c6ab6a69a6,0x2902234c0d2880d2600deab6a69a6,0x9b5ff3b9ff2eb6a69a6,0x78619786038de198dc471481198203980300dc0daeb6a69a6,0x7665aacb8e69a6]
lemma beQ:ao2.all (evaluate 920 0 2)=true:=XJ
def ao3:List cZ:=zPR 17 0x9037a81be40dea06f9037a81bd40dea06f [0x7567c2eb8e69a6,0x74855ae92e69a6,0x74835a6b2e69a6,0x7487698073ae9ae69a6,0x3b46469aae69a6,0x1d9cf024b8ae3ae69a6,0x73cb9acbae69a6,0x7486b8dc69a6bae69a6]
lemma beR:ao3.all (evaluate 920 0 2)=true:=XJ
def ao4:List cZ:=zPR 18 0x881bda06f481bc906f2c1bcb06f281bd206f [0x1adcf024e08ebae69a6,0x73ce12ebae69a6,0x7678ac8e48ae72391c,0x6b789c9648ae72391c,0x28489b6fed,0x8dc738d873ae9aaa9a6,0x1d9f01cdc81cdc4ea6aaa9a6,0x1d9ed1d9e11d9df1cdc5e9aaaa9a6]
lemma beS:ao4.all (evaluate 920 0 2)=true:=XJ
def ao5:List cZ:=zPR 18 0x281bd206f881bd206f481be206f881bda06f [0x1adf01a5c81a5c49baaaa9a6,0x1aded1ade11addf1a5c56baaaa9a6,0x1ce5e1ce5d1cdc7024b9ae3aaa9a6,0x1d9ee1d9d1acbaaa9a6,0x9806997869a6baaa9a6,0x1a6361a6351a5c7024e18ebaaa9a6,0x1adee1add12ebaaa9a6,0x7c055ae99ab9a6]
lemma beT:ao5.all (evaluate 920 0 2)=true:=XJ
def ao6:List cZ:= [
  aD 47 1 2 1 0x7c035a6b9ab9a6,
  aD 47 1 2 1 0x39c64a5aba96a6,
  aD 47 1 3 1 0x220805db253a48dc91c,
  aD 47 1 3 1 0x20a85e4aed3a48dc91c,
  jV 47 1 2 1 0xa54023bbab266a6,
  aD 47 1 2 1 0xddcfeaeb266a6,
  aD 47 1 2 1 0x28dc5b9aa666a6,
  aD 47 1 2 1 0x8dc40adaa666a6
]
lemma beU:ao6.all (evaluate 920 0 2)=true:=XJ
def ao7:List cZ:=zPR 17 0x9037c81bd40dea06f5037a81bd40dea06f [0xfdc5bbaa666a6,0x349c56aea666a6,0xa1c5eaea666a6,0xa03aaeea666a6,0x980256aba666a6,0xfc22baba666a6,0x290100fc047eb6a66a6,0x34c0c0a002adf6a66a6]
lemma beV:ao7.all (evaluate 920 0 2)=true:=XJ
def ao8:List cZ:=zPR 16 0xa06fa06fb06fb06fa06fa06fa06fa06f [0x2e1c5b9aea66a6,0x381c56aeea66a6,0xa106eae9ae66a6,0xa1068a6bae66a6,0x5274a596436c71c91c,0x3774ac92c36c71c91c,0x2e5c5b9aaaa6a6,0x385c56aeaaa6a6]
lemma beW:ao8.all (evaluate 920 0 2)=true:=XJ
def ao9:List cZ:= [
  jV 47 1 2 1 0xc90007eaa9a9aa6,
  aD 47 1 2 7 0x854d3834d3738d3710d3854378342871028aea9a9aa6,
  jV 47 1 2 1 0xc50007aba9a9aa6,
  aD 47 1 2 3 0x11cd411cd20f8d26fa9a9aa6,
  aD 47 1 2 3 0xc0ac0c0a309ca3e9b9a9aa6,
  aD 47 1 2 7 0x7fca47dca4738a4710a47fc527dc3f7103faab9a9aa6,
  aD 47 1 2 1 0xa20eeaaa66aa6,
  aD 47 1 2 15 0x8dc5e9805e71c5e28c5e87a03872039683095c3087030784307783095c278dc278442771c27aeaa66aa6
]
lemma beX:ao9.all (evaluate 920 0 2)=true:=XJ
def aoa:List cZ:= [
  aD 47 1 2 1 0xfdf8abaa66aa6,
  aD 47 1 2 15 0x9805c8dc5c71c5c3485c8221981a199f0479e0478184778447778479e03e9803e7ec3e71c3eaaba66aa6,
  aD 47 1 2 2 0x28a1534c00eaa6a6aa6,
  aD 47 1 2 3 0x2b6032884434c44aea6a6aa6,
  aD 47 1 2 2 0x371ff29000aba6a6aa6,
  aD 47 1 2 3 0x356193702b2902baab6a6aa6,
  aD 47 1 2 1 0xde17eaa2e6aa6,
  jV 47 1 2 1 0xa540a6aba2e6aa6
]
lemma beY:aoa.all (evaluate 920 0 2)=true:=XJ
def aob:List cZ:= [
  aD 47 1 1 1 0xb873fbffd,
  aD 47 1 1 1 0xe073dfffd,
  jV 47 1 2 1 0xe140479a6ca9ea6,
  aD 47 1 2 1 0x34a0ea756a6ea6,
  aD 47 1 2 1 0x28df8d696a6ea6,
  aD 47 1 2 3 0x379f82da0e18dd2a693a9ba6,
  aD 47 1 2 2 0x379cf2d9cf69a3a9ba6,
  aD 47 1 2 6 0x16e0e16df8378443783a2d82b2d822a69a66ba6
]
lemma beZ:aob.all (evaluate 920 0 2)=true:=XJ
def aoc:List cZ:= [
  aD 47 1 2 4 0x2b42b28c2b28c22378096a9a66ba6,
  aD 47 1 2 4 0x35444348443483a2d809a5aa66ba6,
  aD 47 1 2 1 0x2b02b6a96a6ba6,
  aD 47 1 2 1 0x35044a5a6a6ba6,
  aD 47 1 2 2 0x379c52d9c569a6a6ba6,
  jV 47 1 2 1 0xc30007a69a6eba6,
  aD 47 1 2 1 0x799a6aaade6,
  jV 47 1 3 1 0xc607094b158e48e3d1c
]
lemma bf0:aoc.all (evaluate 920 0 2)=true:=XJ
def aod:List cZ:= [
  aD 47 1 3 1 0x16e2b157248e3d1c,
  aD 47 1 3 1 0x3087a4b157248e3d1c,
  aD 47 1 3 1 0x478222b257248e3d1c,
  jV 47 1 3 1 0xe060a2b1591c723d1c,
  aD 47 1 3 1 0xa37f24aa591c723d1c,
  aD 47 1 3 1 0xd28494b2591c723d1c,
  aD 47 1 3 1 0xa18e2aa552c723d1c,
  jV 47 1 3 1 0xe0e0a2b15924923d1c
]
lemma bf1:aod.all (evaluate 920 0 2)=true:=XJ
def aoe:List cZ:=zPR 17 0x5008a8046405320285014a80a160deb06f [0xbc1e54b15924923d1c,0x811e62aa5924923d1c,0x8d87eaaab79db6,0x9787baaab79db6,0xa107b8d47eaaab79ab6,0xa107e9747baaab79ab6,0x1d416ab6ab9ab6,0x1b016daaab9ab6]
lemma bf2:aoe.all (evaluate 920 0 2)=true:=XJ
def aof:List cZ:= [
  aD 17 0 2 1 0x1d5e26e7ab9ab6,
  aD 17 0 2 1 0x1b1e29dbab9ab6,
  aD 32 0 2 2 0x784757846caaaab6ab6,
  aD 40 0 2 3 0x8d4e2a12298d47baaaab6ab6,
  aD 41 0 2 3 0x974baa12309747eaaaab6ab6,
  aD 47 1 3 1 0x1f58572b9391c72399c,
  aD 47 1 3 1 0x1f27ff279591c72399c,
  jV 47 1 2 1 0xa94122b9aa5aa5a
]
lemma bf3:aof.all (evaluate 920 0 2)=true:=XJ
def aog:List cZ:=zPR 17 0x5837a81be60df306f5837ac1be40dea06f [0xd5ff6aea5aa5a,0x149ce0ddcebaea5aa5a,0xd6738e92c91b9246e4,0xb073a587491b9246e4,0xd67fcd60a8e92c7239246e4,0xb0854b010e58747239246e4,0x44947cb69aa5a,0x1d93c5da6d7239246e4]
lemma bf4:aog.all (evaluate 920 0 2)=true:=XJ
def aoh:List cZ:=zPR 18 0x2c1bcb06f481bcb06f2c1be206f2c1bca06f [0x34ca2df69aa5a,0x1d53b8daed7239246e4,0x8664a80e6d864f180cee7df69aa5a,0xb8975da6d9639246e4,0xe08d4daed9639246e4,0x881d1829d1bae2daa5a,0x1f8348db2c52b9246e4,0x20e28e586d52b9246e4]
lemma bf5:aoh.all (evaluate 920 0 2)=true:=XJ
def aoi:List cZ:=zPR 17 0x5837ac1bd60df206f4837c81bd40dea06f [0x22ce08eeadaa5a,0x304b8ba3adaa5a,0x1ce841ce35ba6aaaa5a,0x226a1dbff3,0x1a6841a65d9aeaaaa5a,0xd57546aed91b7646e4,0xad765da3591b7646e4,0x1d53545ced8e3ae38e4]
lemma bf6:aoi.all (evaluate 920 0 2)=true:=XJ
def aoj:List cZ:=zPR 17 0x9837a81bd60deb06f9037a81bd40deb06f [0x1d92b5da2e8e3ae38e4,0x85455ada99a99a,0x7fc356ab99a99a,0x7385273837aeb99a99a,0x1ce358cd258e39238e4,0x1ce2c24a668e39238e4,0x250117ce69a99a,0x1ff3582a358cd257239238e4]
lemma bf7:aoj.all (evaluate 920 0 2)=true:=XJ
def aok:List cZ:=zPR 18 0x2c1bcb06f481bd306f881bcb06f281bcb06f [0xf1765da6d7239238e4,0x3280d39f69a99a,0xee754daed7239238e4,0x92a199b6033c6193ba037df69a99a,0x2152c0432c24a667239238e4,0x746207460aaeb39a99a,0xd27e0db255639238e4,0xa383a4a6d5639238e4]
lemma bf8:aok.all (evaluate 920 0 2)=true:=XJ
def aol:List cZ:=zPR 18 0x881bd206f241bd206f2c1bcb06f281bca06f [0x2e0c1aecb9a99a,0x3808bb2bb9a99a,0x25d2e1da6d92b9238e4,0x235380daed92b9238e4,0xa10738d473ae9aaa99a,0x287899bfeb,0xa106997469a6baaa99a,0x865f080df011dd20c1d2bae99d69a]
lemma bf9:aol.all (evaluate 920 0 2)=true:=XJ
def aom:List cZ:= [
  aD 47 1 2 1 0xaa692ee99d69a,
  jV 47 1 2 1 0x914443b8b99d69a,
  aD 47 1 2 1 0x288437eeb1a69a,
  aD 47 1 2 1 0x3702ab9fb1a69a,
  aD 47 1 2 1 0x1d9deb9ab9a69a,
  aD 47 1 2 1 0x1adde6aeb9a69a,
  jV 47 1 2 1 0x9104d27eb8da69a,
  aD 47 1 2 1 0xa8dcadf8da69a
]
lemma bfa:aom.all (evaluate 920 0 2)=true:=XJ
def aon:List cZ:=zPR 16 0xa06fa06fa06fa06fa06fa06fa06fa06f [0x77876adaada69a,0x7786b6abada69a,0x8d86eae9aaa69a,0x1ba36ba6aaa69a,0x2e25eb9aaaa69a,0x978b8adaaaa69a,0x1a25e9aeaaa69a,0x382366aeaaa69a]
lemma bfb:aon.all (evaluate 920 0 2)=true:=XJ
def aoo:List cZ:=zPR 18 0x281bca06f281be206f281bca06f281bca06f [0x97868a6baaa69a,0x8d8e06abaaa69a,0x90c43acea5769a,0x9a42a3aba5769a,0x7c2197c2037484774830aeba5769a,0x73cd3aea69da9a,0x73ca4aab69da9a,0x3202b3aaa5aa9a]
lemma bfc:aoo.all (evaluate 920 0 2)=true:=XJ
def aoq:List cZ:= [
  aD 47 1 2 1 0x77c30aeaa5aa9a,
  aD 47 1 2 1 0x23844a8ea5aa9a,
  aD 47 1 2 1 0x90c307dea5aa9a,
  aD 47 1 2 1 0x77c47aaba5aa9a,
  aD 47 1 2 1 0x9a44779fa5aa9a,
  aD 47 1 2 1 0xc1dfbaa99aa9a,
  aD 47 1 2 1 0xacc82ea99aa9a,
  jV 47 1 2 1 0x954043aae99aa9a
]
lemma bfd:aoq.all (evaluate 920 0 2)=true:=XJ
def aor:List cZ:= [
  jV 47 1 2 1 0x918443a8b99aa9a,
  aD 47 1 2 1 0xc2437db99aa9a,
  jV 47 1 2 1 0x9548436df99aa9a,
  aD 47 1 2 1 0x34dcfbaa697a9a,
  aD 47 1 2 1 0x291cfaae697a9a,
  aD 47 1 2 1 0x39c79a69aaae9a,
  aD 47 1 2 1 0x1e4e79a6aaae9a,
  jV 47 1 2 1 0xe10023a5aa5ab9a
]
lemma bfe:aor.all (evaluate 920 0 2)=true:=XJ
def aos:List cZ:= [
  jV 47 1 2 1 0xe1402369aa5ab9a,
  aD 47 1 2 3 0xa122ca12281e5c5a69aaab9a,
  aD 47 1 2 2 0x1e65e1e636a699bab9a,
  aD 47 1 2 1 0x246399a99aada,
  aD 47 1 2 1 0x73c6369a99aada,
  aD 47 1 2 3 0x8b2848a284714799a6aaaada,
  aD 47 1 2 2 0x978798d8799a6a7aada,
  aD 47 1 3 1 0x1ed80e49a395391e524
]
lemma bff:aos.all (evaluate 920 0 2)=true:=XJ
def aot:List cZ:=zPR 18 0xe81be106f841bda06f681be106f841bcb06f [0x1ed867472495391e524,0x1cf25010a1c103b4083c7bbb7,0x1cf3280ca1c0c3b4083b9fbb7,0x866458666b11e6bbaa9a9a6a,0x80e6b80e450c245aae9a9a6a,0x1cf3c5ce3c4093c409253b7b7,0x1cf3b9ce3b8093b809329f7b7,0x8668786642866688666011e8711e4211e68baa6a9a6a]
lemma bfg:aot.all (evaluate 920 0 2)=true:=XJ
def aou:List cZ:=zPR 18 0x2808ca02348051206f481bca06f281bfa06f [0x80e8780e6880e4280e370c2870c2680c242aae6a9a6a,0x3200d3aaa66a6a,0x23811a8ea66a6a,0x7445202852eaa69aa6a,0x7443702837aba69aa6a,0x8cded8a9edaaae6ae6a,0x7b46cab9daae6a,0x806caaddaae6a]
lemma bfh:aou.all (evaluate 920 0 2)=true:=XJ
def aov:List cZ:=zPR 17 0x5014e80a14050a0035011a80554046a023 [0x7b475e6adaae6a,0x8075b6adaae6a,0x7486cab9aaae6a,0x246cab9aaae6a,0x228e2aadaaae6a,0x2046aaadaaae6a,0xa106a8d86a8d46a7adaaae6a,0x9746a7adaaae6a]
lemma bfi:aov.all (evaluate 920 0 2)=true:=XJ
def aow:List cZ:=zPR 17 0xd014a80a2404920145014a80114046a015 [0x74875e6aaaae6a,0x2475e6aaaae6a,0x300bab6aaaae6a,0x2f071b6aaaae6a,0x8cdce8a9ceaaaaaae6a,0x1d5d11b1d1aaaaaae6a,0x8d471b5eaaae6a,0xa10719787197471b5eaaae6a]
lemma bfj:aow.all (evaluate 920 0 2)=true:=XJ
def aox:List cZ:=zPR 18 0x841be106f681bda06f841be106f281bca06f [0x34c82ea9a99aa,0x448ea8b9a99aa,0x9473e87040ed040f1023bd6f,0xca73e87030ed030ee021fd6f,0x916199ae199ac47aeaa669aa,0x9ae039160391430aaba669aa,0xf173cf1738f102494027b76f,0xee73cee738ee024ca025f76f]
lemma bfk:aox.all (evaluate 920 0 2)=true:=XJ
def aoy:List cZ:=zPR 18 0x28050a01428050a014481bd206fe81bfa06f [0xa1e1990a199a21998219a1c47908479a047aea6a69aa,0xa1e039a20390a038de03a1c309a03090830aab6a69aa,0x149d11480aeaa69a9aa,0xddd10dc0aaba69a9aa,0x1b1edab6e6adaa,0x1d5eddaae6adaa,0x1d4209eae6adaa,0x1b020aa7e6adaa]
lemma bfl:aoy.all (evaluate 920 0 2)=true:=XJ
def aoz:List cZ:=zPR 17 0x50024808e402aa024500a2809140292023 [0x7b6337b62aaaadaadaa,0x1b009ab6aaadaa,0x1b1d2ab6aaadaa,0x1d409daaaaadaa,0x1d5d2daaaaadaa,0x744757446caaaaaadaa,0x73a3373a2aaaaaaadaa,0x2e8c09eaaaadaa]
lemma bfm:aoz.all (evaluate 920 0 2)=true:=XJ
def aoA:List cZ:=zPR 17 0x9037e80694032a01ad00ca80654006a01a [0x1c4bc9eaaaadaa,0x3888aaa7aaadaa,0x1a881aa7aaadaa,0x1aa841aa361aa356e7aaadaa,0x1aa5d6e7aaadaa,0x1c6359dbaaadaa,0x1c6841c65e1c65d9dbaaadaa,0x42430408ea9a9ac6aa]
lemma bfn:aoA.all (evaluate 920 0 2)=true:=XJ
def aoB:List cZ:=zPR 20 0x8106f1206f1206f0a06f0a06f0a06f0a06f1206f [0x3269030c86aa9ac6aa,0xfdc8baa69a6aa,0x7203faea69a6aa,0xa1c8aae69a6aa,0x72028aab69a6aa,0x90c1023810a9aa636aa,0x9a40c3200c6aaa636aa,0x20e34dce371f8291ce288479f8477c0477b4477a0477444735430970307c0307b43079030744302b7fbbf]
lemma bfo:aoB.all (evaluate 920 0 2)=true:=XJ
def aoC:List cZ:=zPR 20 0x8106f1106f1106f1206f4106f8106f1206f4106f [0x2193521934a032b20328c47980473b4308dc303b7f7bf,0x85e0380619aaa3a9aaa,0xd3838dc738a47e0a273a7e11df011ded11de811dd111cd511e5c0c1f00c1ed0c1e40c1d10c0ad0c3fd7f,0xd4864d2864ac80ca380e6011ced11e370c0ed0c3f77f,0x80e1786601aaa2e6aaa,0x2011c200c3fcff,0x4708030083faff,0x527c0478043f7edf014a0111dfb0fc5b720377c03085c28844280fdc816df00de170c2110a03f0a3f6ff]
lemma bfp:aoC.all (evaluate 920 0 2)=true:=XJ
def aoD:List cZ:= [
  aD 47 1 2 1 0x328307aa69aaaa,
  aD 47 1 2 1 0xc0ca6ea69aaaa,
  aD 47 1 2 1 0x25047a9e69aaaa,
  jV 47 1 2 1 0x950452a9b69aaaa,
  aD 4 0 2 3 0x39c7b2f47b2ec7b7aaaaaaaa,
  aD 41 0 2 5 0x304ba2f0ba2f07e2f07b2f06a7aaaaaaaa,
  aD 4 0 2 3 0x1ece71ecbd1ecbb6eaaaaaaa,
  aD 26 0 2 5 0x2e8c12e8bc1f8bc1ecbc1a8bc6eaaaaaaa
]
lemma bfq:aoD.all (evaluate 920 0 2)=true:=XJ
def aoE:List cZ:=zPR 18 0x68069a019a8065a003680a5a028a80a1a003 [0x39c7e2087e2007ea9eaaaaaa,0x22ce2204e22047b2047e20471a9eaaaaaa,0x8d6298d6308d87179eaaaaaa,0x97630976299786a79eaaaaaa,0x1f8e71f8821f880a9baaaaaa,0x3888b388811ec811f8811c481a9baaaaaa,0x8a6358c2351c6366dbaaaaaa,0x8c25d8a65d1aa5e6dbaaaaaa]
lemma bft:aoE.all (evaluate 920 0 2)=true:=XJ
def aoF:List cZ:=zPR 20 0x120110b06f0b06f0b06f0b06f12020f2011f2020 [0x8de30982308dc7e9807e7207e71c7e8dc71980717207171c71982298de299807b8dc7b7207b71c7b9806a8dc6a7206a71c6a7463371e30028750047e004717462a71e290286c0047b0046aaaa7aaaaa,0x8c2378c2601fa371fa601f9c81f9c71c6371c6601c5c81c5c78a6608a6371ee601ee371edc81edc71aa601aa371a9c81a9c78cdd18c1c71d40a1f8011c4018a9d18a5c71b00a1ec011a801aaa6eaaaa,0x786337862aaaa7aa7aa,0x25c765d8eb95391e924,0x27e755d6ec95391e924,0x257765d8eb91b91e924,0x278755d6ec91b91e924,0x8cde18a9e1aaa6ea6ea]
lemma bfv:aoF.all (evaluate 920 0 2)=true:=XJ
def aoG:List cZ:=zPR 16 0xa06fa06fb06fb06fb06fb06fb06fb06f [0x2037b6499c8ab91ad24,0x2197b739248ab91ad24,0x1d995dcadd8e391cd24,0x1d59e1bae58e391cd24,0x1d9971cadd8ab91cd24,0x1d59f9bae58ab91cd24,0x281fa693b8a7a,0x341fa7599aa7a]
lemma bfw:aoG.all (evaluate 920 0 2)=true:=XJ
def aoH:List cZ:=zPR 17 0x5037c81bd40dea06f5037a81be40dea06f [0x441fd6999aa7a,0x801f0241fa6999aa7a,0x73c1fa6969aa7a,0x7c0a9a62f29ba,0x7c0d9b5a5a9ba,0x7c11d66a5a9ba,0x7c2007c099a6a5a9ba,0x7dcf9a669a9ba]
lemma bfx:aoH.all (evaluate 920 0 2)=true:=XJ
def aoI:List cZ:=zPR 16 0xa06fb06fa06fb06fa06fa06fa06fa06f [0x71c3faa9e1daba,0x71c28a6ae1daba,0xfdc7aa6c97aba,0xa1c79aac97aba,0xb88db47238e49638ac,0x2e08bae99ab98e,0xe097a47a38e49638ac,0x380c1a6b9ab98e]
lemma bfy:aoI.all (evaluate 920 0 2)=true:=XJ
def aoJ:List cZ:=zPR 18 0x881bd201528090a01428090a014281bca06f [0xa10b8ae9a6e68e,0xa10e0a6ba6e68e,0x1b1eeb79a9ba9e,0x1b1cfb79a9ba9e,0x1d5eee6da9ba9e,0x1d5cfe6da9ba9e,0x738757386caaa9dba9e,0x73cd073c9804498034d0a696a9b2e]
lemma bfz:aoJ.all (evaluate 920 0 2)=true:=XJ
def aoK:List cZ:= [
  aD 47 1 2 1 0x406a69a66b2e,
  aD 47 1 2 1 0x7c220ea9a4ea6e,
  aD 47 1 2 1 0x7c20aa7aa4ea6e,
  aD 47 1 2 1 0x7dd2a696a9cae,
  jV 47 1 2 1 0xd4007a699a99ae,
  aD 47 1 2 1 0x7d61eae99a99ae,
  aD 47 1 2 2 0x7de207c1669a9a99ae,
  aD 47 1 2 1 0x7ca08a6b9a99ae
]
lemma bfA:aoK.all (evaluate 920 0 2)=true:=XJ
def aoL:List cZ:=zPR 17 0x5037a81be40df206f9037e81bd40dea06f [0x7d617ae93a99ae,0x7ca01a6b3a99ae,0x7dee3400926009a69a669ae,0x3c40d3c40c6a9a669ae,0x3b8113b810a5aa669ae,0x328112500da696a69ae,0x9c215ae96a69ae,0x91dffa6b6a69ae]
lemma bfB:aoL.all (evaluate 920 0 2)=true:=XJ
def aoM:List cZ:=zPR 17 0x5837ac1be40dea06f5037a81bd40df206f [0x3c5d53b9d9a696aa9ae,0xfc01adaa4e9ae,0xa0016aba4e9ae,0x34dd5a75a66eae,0x291d9d69a66eae,0x34dc9291cba69a66bae,0xca80d672391ab2592c,0x9486646b391ab2592c]
lemma bfC:aoM.all (evaluate 920 0 2)=true:=XJ
def aoN:List cZ:= [
  aD 47 1 2 2 0x7a2177920169a3a9aee,
  jV 47 1 2 1 0xe100479a69a9ae3,
  jV 47 1 2 1 0xc140079a66a9ae3,
  aD 47 1 2 10 0x18dee16dc52d84418c442d83a378003782b18c2b378222d8009a6a66ae3,
  aD 47 1 2 4 0x37a0e2d9f816c3a16c229a66a6ae3,
  aD 47 1 2 1 0x1e5c89a6aaaae3,
  aD 47 1 3 1 0x1f5129cce495391badd,
  aD 47 1 3 1 0x1f20b9c8e695391badd
]
lemma bfD:aoN.all (evaluate 920 0 2)=true:=XJ
def aoO:List cZ:=zPR 16 0xb06fa029a028a023a023a029a028a06f [0xa10799a6aaaad7,0x8d8e26eaaaada7,0x978baa9baaada7,0x738e26eaaaaaa7,0x738baa9baaaaa7,0x8d87b6dbaaa9e7,0x9787e6dbaaa9e7,0x2362e3391c91cb246a5]
lemma bfE:aoO.all (evaluate 920 0 2)=true:=XJ
def aoP:List cZ:=zPR 17 0x5011a80564048a06f5037a81bd60dea06f [0x22cb8ba6a6ea4b,0x25e382399c91cb246a5,0x304e09aea6ea4b,0x2e284ba69ab68b,0x382849ae9ab68b,0x1d5ce1b1ceaaab5ea9b,0x73c6c9f6a9ea9b,0x7b86c9f6a9ea9b]
lemma bfF:aoP.all (evaluate 920 0 2)=true:=XJ
def aoQ:List cZ:=zPR 17 0x5037c81be40df206fd037a81bd4046a015 [0x73c75da7a9ea9b,0x7b875da7a9ea9b,0x7481f9a66a6e2b,0x7b81f024d0024989a69a9a6b,0x34f1030f16a69a9a6b,0x44ee040ee99a9a9a6b,0x44ca034949a66a9a6b,0x85670ba66a9a6b]
lemma bfG:aoQ.all (evaluate 920 0 2)=true:=XJ
def aoR:List cZ:=zPR 17 0x9037a81bd40dea06f9037a81bd40dea06f [0x7fe479ae6a9a6b,0x720069a6a66a6b,0x879f5ba6a66a6b,0x7881f0581f69aa66a6b,0x821f29aea66a6b,0x85df5ba62e6a6b,0x805f29ae2e6a6b,0x754f1764ee9a66aaa6b]
lemma bfH:aoR.all (evaluate 920 0 2)=true:=XJ
def aoS:List cZ:= [
  aD 47 1 2 1 0x43fb9a98ba6b,
  aD 47 1 2 1 0x4286ae98ba6b,
  aD 47 1 2 1 0x881f0ea698b9ab,
  aD 47 1 2 1 0x829f09ba98b9ab,
  aD 47 1 2 1 0x754d39b59a9eab,
  aD 47 1 2 1 0x764a4d669a9eab,
  aD 47 1 2 2 0x85de8805e469a2e6bab,
  jV 47 1 2 1 0xd00079a69a98eb
]
lemma bfI:aoS.all (evaluate 920 0 2)=true:=XJ
def aoT:List cZ:=paletteRows 18 0x2c1bcb06f481be206f [0x341cf261cf260113400d9a66a68eb,0x724d372ca49a69a9aeb,0x2033293d1c8e2964b25,0x219252389e8e2964b25]
lemma bfJ:aoT.all (evaluate 920 0 2)=true:=XJ
def ai0:List cZ:=ayb ++ aye ++ ayf ++ ayg ++ ayh ++ ayi ++ ayj ++ ayk ++ ayl ++ aym ++ anF ++ anG ++ anH ++ anI ++ anJ ++ anK ++ anL ++ anM ++ anN ++ anO ++ anP ++ anQ ++ anR ++ anS ++ anT ++ anU ++ anV ++ anW ++ anX ++ anY ++ anZ ++ ao0 ++ ao1 ++ ao2 ++ ao3 ++ ao4 ++ ao5 ++ ao6 ++ ao7 ++ ao8 ++ ao9 ++ aoa ++ aob ++ aoc ++ aod ++ aoe ++ aof ++ aog ++ aoh ++ aoi ++ aoj ++ aok ++ aol ++ aom ++ aon ++ aoo ++ aoq ++ aor ++ aos ++ aot ++ aou ++ aov ++ aow ++ aox ++ aoy ++ aoz ++ aoA ++ aoB ++ aoC ++ aoD ++ aoE ++ aoF ++ aoG ++ aoH ++ aoI ++ aoJ ++ aoK ++ aoL ++ aoM ++ aoN ++ aoO ++ aoP ++ aoQ ++ aoR ++ aoS ++ aoT
lemma dpm:ai0.all (evaluate 920 0 2)=true:=by
  simp only [ai0,ZC,bxN,bxO,bxP,bxQ,bxR,bxS,bxT,bxU,bxV,bxW,bet,beu,bev,bew,bex,bey,bez,beA,beB,beC,beD,beE,beF,beG,beH,beI,beJ,beK,beL,beM,beN,beO,beP,beQ,beR,beS,beT,beU,beV,beW,beX,beY,beZ,bf0,bf1,bf2,bf3,bf4,bf5,bf6,bf7,bf8,bf9,bfa,bfb,bfc,bfd,bfe,bff,bfg,bfh,bfi,bfj,bfk,bfl,bfm,bfn,bfo,bfp,bfq,bft,bfv,bfw,bfx,bfy,bfz,bfA,bfB,bfC,bfD,bfE,bfF,bfG,bfH,bfI,bfJ,Z4]
end aY
end
section
open bY eD eW d5
open cP bF BK

end
section
open dD gQ.Num
namespace gQ
def cD:kD:=
  ⟨1884,0,0x7fd082001387fe752005b4802ee2004a88000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008004e1ff4207fe75200bb88016d2004a8800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000007fe3a20062c8018b2000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008016d200bb88012a1ff4208004e1ff9d4800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000802ee2005b48012a2001387fd081ff9d48000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008018b20062c80000200000800001ff8e8,
  (e8Q),
  #[0x2307b9ac5a928398a418820],
  #[
  ⟨0,32767,0,0⟩,⟨1,8191,0,0⟩,⟨2,12287,0,0⟩,⟨13,4351,1,0⟩,⟨22,10815,2,0⟩,⟨28,28735,3,0⟩,⟨29,4159,4,0⟩,⟨30,8255,5,0⟩,⟨35,4095,6,0⟩,⟨39,2815,7,0⟩,⟨43,1279,8,0⟩,⟨47,255,9,0⟩,⟨51,2879,10,0⟩,⟨55,2623,11,0⟩,⟨63,63,12,0⟩,⟨70,8943,13,0⟩,⟨82,9007,14,0⟩,⟨86,8751,0,0⟩,⟨99,1007,15,0⟩,⟨115,815,16,0⟩,⟨119,559,17,0⟩,⟨163,1519,18,0⟩,⟨193,4591,19,0⟩,⟨204,28911,20,0⟩,⟨206,8431,21,0⟩,⟨208,28975,22,0⟩,⟨209,4399,23,0⟩,⟨210,8495,0,0⟩,⟨220,28719,24,0⟩,⟨221,4143,25,0⟩,⟨222,8239,26,0⟩,⟨227,495,27,0⟩,⟨243,303,6,0⟩,⟨255,47,28,0⟩,⟨268,28915,22,0⟩,⟨269,4339,29,0⟩,⟨270,8435,30,0⟩,⟨291,2547,31,0⟩,⟨295,2291,32,0⟩,⟨303,243,33,0⟩,⟨448,29155,34,0⟩,⟨449,4579,35,0⟩,⟨450,8675,36,0⟩,⟨460,28899,37,0⟩,⟨461,4323,38,0⟩,⟨462,8419,39,0⟩,⟨483,483,40,0⟩,⟨495,227,41,0⟩,⟨517,6775,42,0⟩,⟨521,5239,43,0⟩,⟨525,4215,0,0⟩,⟨547,3703,44,0⟩,⟨555,1143,45,0⟩,⟨559,119,46,0⟩,⟨580,29287,47,0⟩,⟨648,29799,48,0⟩,⟨716,28775,49,0⟩,⟨718,8295,50,0⟩,⟨772,30835,51,0⟩,⟨773,6259,51,0⟩,⟨780,28787,0,0⟩,⟨781,4211,0,0⟩,⟨782,8307,0,0⟩,⟨815,115,52,0⟩,⟨972,28771,53,0⟩,⟨973,4195,54,0⟩,⟨974,8291,55,0⟩,⟨1007,99,56,0⟩,⟨1044,31275,57,0⟩,⟨1045,6699,58,0⟩,⟨1046,10795,59,0⟩,⟨1059,3755,60,0⟩,⟨1063,2731,61,0⟩,⟨1079,2603,33,0⟩,⟨1092,29355,48,0⟩,⟨1094,8875,48,0⟩,⟨1108,29227,0,0⟩,⟨1109,4651,0,0⟩,⟨1110,8747,0,0⟩,⟨1143,555,62,0⟩,⟨1160,29867,63,0⟩,⟨1228,28843,64,0⟩,⟨1230,8363,65,0⟩,⟨1244,28715,66,0⟩,⟨1245,4139,67,0⟩,⟨1246,8235,68,0⟩,⟨1279,43,69,0⟩,⟨1284,30883,0,0⟩,⟨1285,6307,0,0⟩,⟨1286,10403,0,0⟩,⟨1319,2211,70,0⟩,⟨1484,28835,71,0⟩,⟨1485,4259,72,0⟩,⟨1486,8355,73,0⟩,⟨1519,163,74,0⟩,⟨2083,3895,75,0⟩,⟨2128,29479,51,0⟩,⟨2176,29991,0,0⟩,⟨2211,1319,76,0⟩,⟨2256,28967,0,0⟩,⟨2257,4391,77,0⟩,⟨2258,8487,78,0⟩,⟨2291,295,79,0⟩,⟨2320,31027,80,0⟩,⟨2512,28963,81,0⟩,⟨2513,4387,82,0⟩,⟨2514,8483,83,0⟩,⟨2547,291,84,0⟩,⟨2562,11831,85,0⟩,⟨2568,29751,57,0⟩,⟨2569,5175,0,0⟩,⟨2570,9271,86,0⟩,⟨2580,31287,87,0⟩,⟨2581,6711,88,0⟩,⟨2588,28727,89,0⟩,⟨2589,4151,90,0⟩,⟨2590,8247,91,0⟩,⟨2595,3639,92,0⟩,⟨2603,1079,6,0⟩,⟨2623,55,93,0⟩,⟨2644,29223,94,0⟩,⟨2645,4647,95,0⟩,⟨2696,29735,0,0⟩,⟨2697,5159,96,0⟩,⟨2698,9255,97,0⟩,⟨2731,1063,98,0⟩,⟨2780,28711,0,0⟩,⟨2781,4135,0,0⟩,⟨2782,8231,0,0⟩,⟨2815,39,99,0⟩,⟨2836,30771,100,0⟩,⟨2837,6195,101,0⟩,⟨2844,28723,102,0⟩,⟨2845,4147,103,0⟩,⟨2846,8243,104,0⟩,⟨2879,51,105,0⟩,⟨3584,32291,106,0⟩,⟨3585,7715,107,0⟩,⟨3586,11811,108,0⟩,⟨3604,31267,109,0⟩,⟨3605,6691,110,0⟩,⟨3606,10787,111,0⟩,⟨3619,3619,112,0⟩,⟨3639,2595,113,0⟩,⟨3668,29219,114,0⟩,⟨3669,4643,115,0⟩,⟨3670,8739,116,0⟩,⟨3703,547,117,0⟩,⟨3720,29731,118,0⟩,⟨3721,5155,119,0⟩,⟨3722,9251,120,0⟩,⟨3755,1059,121,0⟩,⟨3860,30755,122,0⟩,⟨3861,6179,123,0⟩,⟨3862,10275,124,0⟩,⟨3895,2083,125,0⟩,⟨4060,28707,0,0⟩,⟨4061,4131,0,0⟩,⟨4062,8227,0,0⟩,⟨4095,35,33,0⟩,⟨4096,32733,0,0⟩,⟨4097,8157,0,0⟩,⟨4098,12253,0,0⟩,⟨4101,6877,0,0⟩,⟨4105,5341,126,0⟩,⟨4113,6941,127,0⟩,⟨4116,31261,128,0⟩,⟨4117,6685,129,0⟩,⟨4118,10781,130,0⟩,⟨4126,8221,131,0⟩,⟨4131,4061,0,0⟩,⟨4135,2781,0,0⟩,⟨4139,1245,132,0⟩,⟨4143,221,133,0⟩,⟨4147,2845,134,0⟩,⟨4151,2589,135,0⟩,⟨4159,29,136,0⟩,⟨4161,5069,137,0⟩,⟨4164,29389,138,0⟩,⟨4166,8909,139,0⟩,⟨4176,29453,140,0⟩,⟨4177,4877,0,0⟩,⟨4178,8973,0,0⟩,⟨4180,29197,0,0⟩,⟨4181,4621,0,0⟩,⟨4182,8717,0,0⟩,⟨4195,973,141,0⟩,⟨4211,781,0,0⟩,⟨4215,525,0,0⟩,⟨4225,5581,142,0⟩,⟨4232,29901,143,0⟩,⟨4259,1485,144,0⟩,⟨4302,8397,145,0⟩,⟨4306,8461,146,0⟩,⟨4318,8205,147,0⟩,⟨4323,461,148,0⟩,⟨4339,269,149,0⟩,⟨4351,13,150,0⟩,⟨4387,2513,151,0⟩,⟨4391,2257,152,0⟩,⟨4399,209,23,0⟩,⟨4579,449,153,0⟩,⟨4591,193,154,0⟩,⟨4609,7765,155,0⟩,⟨4613,6741,156,0⟩,⟨4617,5205,0,0⟩,⟨4621,4181,0,0⟩,⟨4643,3669,157,0⟩,⟨4647,2645,158,0⟩,⟨4651,1109,0,0⟩,⟨4676,29253,159,0⟩,⟨4678,8773,160,0⟩,⟨4744,29765,161,0⟩,⟨4812,28741,162,0⟩,⟨4868,30801,163,0⟩,⟨4869,6225,0,0⟩,⟨4876,28753,0,0⟩,⟨4877,4177,0,0⟩,⟨5068,28737,164,0⟩,⟨5069,4161,165,0⟩,⟨5140,31241,57,0⟩,⟨5141,6665,0,0⟩,⟨5142,10761,57,0⟩,⟨5155,3721,166,0⟩,⟨5159,2697,48,0⟩,⟨5175,2569,0,0⟩,⟨5188,29321,167,0⟩,⟨5190,8841,48,0⟩,⟨5204,29193,0,0⟩,⟨5205,4617,0,0⟩,⟨5206,8713,0,0⟩,⟨5239,521,168,0⟩,⟨5256,29833,169,0⟩,⟨5324,28809,170,0⟩,⟨5340,28681,171,0⟩,⟨5341,4105,172,0⟩,⟨5380,30849,0,0⟩,⟨5381,6273,0,0⟩,⟨5580,28801,173,0⟩,⟨5581,4225,71,0⟩,⟨6145,7957,174,0⟩,⟨6161,6933,175,0⟩,⟨6179,3861,176,0⟩,⟨6195,2837,177,0⟩,⟨6224,29445,0,0⟩,⟨6225,4869,0,0⟩,⟨6226,8965,78,0⟩,⟨6259,773,78,0⟩,⟨6273,5381,0,0⟩,⟨6307,1285,0,0⟩,⟨6352,28933,146,0⟩,⟨6416,30993,178,0⟩,⟨6608,28929,179,0⟩,⟨6657,7701,180,0⟩,⟨6665,5141,0,0⟩,⟨6676,31253,181,0⟩,⟨6677,6677,182,0⟩,⟨6678,10773,183,0⟩,⟨6684,28693,184,0⟩,⟨6685,4117,185,0⟩,⟨6691,3605,186,0⟩,⟨6699,1045,187,0⟩,⟨6711,2581,188,0⟩,⟨6740,29189,189,0⟩,⟨6741,4613,190,0⟩,⟨6742,8709,191,0⟩,⟨6775,517,192,0⟩,⟨6792,29701,193,0⟩,⟨6876,28677,0,0⟩,⟨6877,4101,0,0⟩,⟨6932,30737,194,0⟩,⟨6933,6161,195,0⟩,⟨6940,28689,196,0⟩,⟨6941,4113,197,0⟩,⟨7700,31233,198,0⟩,⟨7701,6657,199,0⟩,⟨7715,3585,200,0⟩,⟨7764,29185,201,0⟩,⟨7765,4609,202,0⟩,⟨7816,29697,203,0⟩,⟨7956,30721,204,0⟩,⟨7957,6145,205,0⟩,⟨8156,28673,0,0⟩,⟨8157,4097,0,0⟩,⟨8158,8193,0,0⟩,⟨8191,1,0,0⟩,⟨8192,32734,0,0⟩,⟨8193,8158,0,0⟩,⟨8194,12254,0,0⟩,⟨8198,10974,0,0⟩,⟨8202,9438,206,0⟩,⟨8204,28894,207,0⟩,⟨8205,4318,208,0⟩,⟨8206,8414,209,0⟩,⟨8210,11038,210,0⟩,⟨8221,4126,211,0⟩,⟨8227,4062,0,0⟩,⟨8231,2782,0,0⟩,⟨8235,1246,212,0⟩,⟨8239,222,213,0⟩,⟨8243,2846,214,0⟩,⟨8247,2590,215,0⟩,⟨8255,30,216,0⟩,⟨8258,9166,217,0⟩,⟨8262,8910,218,0⟩,⟨8274,8974,0,0⟩,⟨8278,8718,0,0⟩,⟨8291,974,219,0⟩,⟨8295,718,220,0⟩,⟨8307,782,0,0⟩,⟨8322,9678,221,0⟩,⟨8330,9422,222,0⟩,⟨8355,1486,223,0⟩,⟨8363,1230,224,0⟩,⟨8386,8654,225,0⟩,⟨8396,28878,226,0⟩,⟨8397,4302,227,0⟩,⟨8398,8398,228,0⟩,⟨8402,8462,0,0⟩,⟨8412,28686,229,0⟩,⟨8414,8206,230,0⟩,⟨8419,462,231,0⟩,⟨8431,206,232,0⟩,⟨8435,270,233,0⟩,⟨8460,28882,22,0⟩,⟨8461,4306,22,0⟩,⟨8462,8402,0,0⟩,⟨8483,2514,234,0⟩,⟨8487,2258,51,0⟩,⟨8495,210,0,0⟩,⟨8652,28866,235,0⟩,⟨8654,8386,236,0⟩,⟨8675,450,237,0⟩,⟨8706,11862,238,0⟩,⟨8708,31318,239,0⟩,⟨8709,6742,240,0⟩,⟨8712,29782,241,0⟩,⟨8713,5206,0,0⟩,⟨8714,9302,0,0⟩,⟨8716,28758,0,0⟩,⟨8717,4182,0,0⟩,⟨8718,8278,0,0⟩,⟨8739,3670,242,0⟩,⟨8747,1110,0,0⟩,⟨8751,86,0,0⟩,⟨8772,29254,243,0⟩,⟨8773,4678,244,0⟩,⟨8840,29766,0,0⟩,⟨8841,5190,96,0⟩,⟨8842,9286,0,0⟩,⟨8875,1094,96,0⟩,⟨8908,28742,245,0⟩,⟨8909,4166,246,0⟩,⟨8910,8262,247,0⟩,⟨8943,70,248,0⟩,⟨8964,30802,249,0⟩,⟨8965,6226,51,0⟩,⟨8972,28754,0,0⟩,⟨8973,4178,0,0⟩,⟨8974,8274,0,0⟩,⟨9007,82,250,0⟩,⟨9164,28738,251,0⟩,⟨9166,8258,252,0⟩,⟨9251,3722,253,0⟩,⟨9255,2698,193,0⟩,⟨9271,2570,86,0⟩,⟨9284,29322,254,0⟩,⟨9286,8842,0,0⟩,⟨9300,29194,0,0⟩,⟨9302,8714,0,0⟩,⟨9352,29834,255,0⟩,⟨9420,28810,256,0⟩,⟨9422,8330,257,0⟩,⟨9436,28682,258,0⟩,⟨9438,8202,259,0⟩,⟨9476,30850,0,0⟩,⟨9478,10370,0,0⟩,⟨9676,28802,260,0⟩,⟨9678,8322,261,0⟩,⟨10242,12054,262,0⟩,⟨10256,31510,263,0⟩,⟨10275,3862,264,0⟩,⟨10320,29446,265,0⟩,⟨10370,9478,0,0⟩,⟨10403,1286,0,0⟩,⟨10448,28934,152,0⟩,⟨10512,30994,266,0⟩,⟨10704,28930,267,0⟩,⟨10761,5142,268,0⟩,⟨10773,6678,269,0⟩,⟨10781,4118,270,0⟩,⟨10787,3606,271,0⟩,⟨10795,1046,272,0⟩,⟨10815,22,273,0⟩,⟨10836,29190,274,0⟩,⟨10888,29702,268,0⟩,⟨10972,28678,0,0⟩,⟨10974,8198,0,0⟩,⟨11028,30738,275,0⟩,⟨11036,28690,276,0⟩,⟨11038,8210,277,0⟩,⟨11811,3586,278,0⟩,⟨11831,2562,279,0⟩,⟨11860,29186,280,0⟩,⟨11862,8706,281,0⟩,⟨11912,29698,282,0⟩,⟨12052,30722,283,0⟩,⟨12054,10242,122,0⟩,⟨12252,28674,0,0⟩,⟨12253,4098,0,0⟩,⟨12254,8194,0,0⟩,⟨12287,2,0,0⟩,⟨28672,32732,284,0⟩,⟨28673,8156,0,0⟩,⟨28674,12252,0,0⟩,⟨28676,31452,285,0⟩,⟨28677,6876,0,0⟩,⟨28678,10972,0,0⟩,⟨28680,29916,286,0⟩,⟨28681,5340,287,0⟩,⟨28682,9436,288,0⟩,⟨28686,8412,289,0⟩,⟨28688,31516,290,0⟩,⟨28689,6940,291,0⟩,⟨28690,11036,292,0⟩,⟨28693,6684,293,0⟩,⟨28707,4060,0,0⟩,⟨28711,2780,0,0⟩,⟨28715,1244,294,0⟩,⟨28719,220,295,0⟩,⟨28723,2844,296,0⟩,⟨28727,2588,297,0⟩,⟨28735,28,298,0⟩,⟨28736,29644,299,0⟩,⟨28737,5068,300,0⟩,⟨28738,9164,301,0⟩,⟨28740,29388,302,0⟩,⟨28741,4812,303,0⟩,⟨28742,8908,304,0⟩,⟨28752,29452,305,0⟩,⟨28753,4876,0,0⟩,⟨28754,8972,0,0⟩,⟨28756,29196,306,0⟩,⟨28758,8716,0,0⟩,⟨28771,972,307,0⟩,⟨28775,716,308,0⟩,⟨28787,780,0,0⟩,⟨28800,30156,309,0⟩,⟨28801,5580,310,0⟩,⟨28802,9676,311,0⟩,⟨28808,29900,312,0⟩,⟨28809,5324,313,0⟩,⟨28810,9420,314,0⟩,⟨28835,1484,142,0⟩,⟨28843,1228,315,0⟩,⟨28866,8652,316,0⟩,⟨28878,8396,317,0⟩,⟨28882,8460,146,0⟩,⟨28894,8204,318,0⟩,⟨28899,460,319,0⟩,⟨28911,204,320,0⟩,⟨28915,268,146,0⟩,⟨28928,31184,321,0⟩,⟨28929,6608,322,0⟩,⟨28930,10704,323,0⟩,⟨28932,30928,324,0⟩,⟨28933,6352,22,0⟩,⟨28934,10448,77,0⟩,⟨28963,2512,81,0⟩,⟨28967,2256,0,0⟩,⟨28975,208,146,0⟩,⟨29155,448,325,0⟩,⟨29184,32340,326,0⟩,⟨29185,7764,327,0⟩,⟨29186,11860,328,0⟩,⟨29188,31316,329,0⟩,⟨29189,6740,330,0⟩,⟨29190,10836,331,0⟩,⟨29192,29780,332,0⟩,⟨29193,5204,0,0⟩,⟨29194,9300,0,0⟩,⟨29196,28756,333,0⟩,⟨29197,4180,0,0⟩,⟨29219,3668,334,0⟩,⟨29223,2644,335,0⟩,⟨29227,1108,0,0⟩,⟨29252,29252,336,0⟩,⟨29253,4676,337,0⟩,⟨29254,8772,338,0⟩,⟨29287,580,339,0⟩,⟨29320,29764,284,0⟩,⟨29321,5188,340,0⟩,⟨29322,9284,341,0⟩,⟨29355,1092,96,0⟩,⟨29388,28740,342,0⟩,⟨29389,4164,343,0⟩,⟨29444,30800,344,0⟩,⟨29445,6224,0,0⟩,⟨29446,10320,265,0⟩,⟨29452,28752,345,0⟩,⟨29453,4176,346,0⟩,⟨29479,2128,78,0⟩,⟨29644,28736,347,0⟩,⟨29696,32392,348,0⟩,⟨29697,7816,349,0⟩,⟨29698,11912,350,0⟩,⟨29700,31368,351,0⟩,⟨29701,6792,97,0⟩,⟨29702,10888,57,0⟩,⟨29731,3720,118,0⟩,⟨29735,2696,0,0⟩,⟨29751,2568,268,0⟩,⟨29764,29320,344,0⟩,⟨29765,4744,161,0⟩,⟨29766,8840,0,0⟩,⟨29780,29192,352,0⟩,⟨29782,8712,353,0⟩,⟨29799,648,96,0⟩,⟨29832,29832,354,0⟩,⟨29833,5256,355,0⟩,⟨29834,9352,356,0⟩,⟨29867,1160,357,0⟩,⟨29900,28808,358,0⟩,⟨29901,4232,359,0⟩,⟨29916,28680,360,0⟩,⟨29956,30848,361,0⟩,⟨29991,2176,0,0⟩,⟨30156,28800,362,0⟩,⟨30720,32532,363,0⟩,⟨30721,7956,364,0⟩,⟨30722,12052,365,0⟩,⟨30736,31508,366,0⟩,⟨30737,6932,367,0⟩,⟨30738,11028,368,0⟩,⟨30755,3860,262,0⟩,⟨30771,2836,369,0⟩,⟨30800,29444,284,0⟩,⟨30801,4868,370,0⟩,⟨30802,8964,371,0⟩,⟨30835,772,78,0⟩,⟨30848,29956,372,0⟩,⟨30849,5380,0,0⟩,⟨30850,9476,0,0⟩,⟨30883,1284,0,0⟩,⟨30928,28932,373,0⟩,⟨30992,30992,374,0⟩,⟨30993,6416,375,0⟩,⟨30994,10512,376,0⟩,⟨31027,2320,377,0⟩,⟨31184,28928,378,0⟩,⟨31233,7700,379,0⟩,⟨31241,5140,268,0⟩,⟨31253,6676,380,0⟩,⟨31261,4116,381,0⟩,⟨31267,3604,382,0⟩,⟨31275,1044,268,0⟩,⟨31287,2580,383,0⟩,⟨31316,29188,384,0⟩,⟨31318,8708,385,0⟩,⟨31368,29700,386,0⟩,⟨31452,28676,387,0⟩,⟨31508,30736,388,0⟩,⟨31510,10256,389,0⟩,⟨31516,28688,390,0⟩,⟨32291,3584,391,0⟩,⟨32340,29184,392,0⟩,⟨32392,29696,393,0⟩,⟨32532,30720,394,0⟩,⟨32732,28672,344,0⟩,⟨32733,4096,0,0⟩,⟨32734,8192,0,0⟩,⟨32767,0,0,0⟩
  ],
  [], #[a86,a87,a88,a89,a8a,a8b,a8c,a8d,a8e,a8f,a3i,a3j,a3k,a3l,a3m,a3n,a3o,a3p,a3q,a3r,a3s,a3t,a3u],0x80000000700000000000000000000000000000000000000000800000007000000000000000000000000008000000070000800000007000000080000800700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000070700000800000007000000000000800000007000080000000700000808008087070070700080000000700000000000000000000000000000000000000080000000700000008000000070000000000080000000700080000000700000008000800070007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000007000000000000000000000000000000000000000008000000070800080007000700000000800000007000080008000700070008000880070007700008000000070000000000000000000000000000000000000008080000070700000800000007000000008000000070000000080000000700000888800007777000080080000700700000000000000000000000000000000000080880000707780088008700770070000080800000707008800880077007780888888707777770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000007000000000000000000000000000000000000000008000000070000000000000000000000000080000000700008000000070000000800008007000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080800000707000008000000070000000000008000000070000800000007000008080080870700707000800000007000000000000000000000000000000000000000800000007000000080000000700000000000800000007000800000007000000080008000700070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000070000000000000000000000000000000000000000080000000708000800070007000000008000000070000800080007000700080008800700077000080000000700000000000000000000000000000000000000080800000707000008000000070000000080000000700000000800000007000008888000077770000800800007007000000000000000000000000000000000000808800007077800880087007700700000808000007070088008800770077808888887077777780000000700000000000000000000000000000000000000000800000007000000000000000000000000008000000070000800000007000000080000800700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000070700000800000007000000000000800000007000080000000700000808008087070070700080000000700000000000000000000000000000000000000080000000700000008000000070000000000080000000700080000000700000008000800070007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000007000000000000000000000000000000000000000008000000070800080007000700000000800000007000080008000700070008000880070007700008000000070000000000000000000000000000000000000008080000070700000800000007000000008000000070000000080000000700000888800007777000080080000700700000000000000000000000000000000000080880000707780088008700770070000080800000707008800880077007780888888707777778000000070000000000000000000000000000000000000000080000000700000000000000000000000000800000007000080000000700000008000080070000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000007070000080000000700000000000080000000700008000000070000080800808707007070008000000070000000000000000000000000000000000000008000000070000000800000007000000000008000000070008000000070000000800080007000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000700000000000000000000000000000000000000000800000007080008000700070000000080000000700008000800070007000800088007000770000800000007000000000000000000000000000000000000000808000007070000080000000700000000800000007000000008000000070000088880000777700008008000070070000000000000000000000000000000000008088000070778008800870077007000008080000070700880088007700778088888870777777⟩
end gQ
end
section
def P8.y4e :Nat:= 0x12331fe2088a1b8404840009000010a021e022e1ca90c41e0183761e804761461c4308d0409d8711390c070d2279a850c0a274264e1848438f90388f8e0f1218816340832b9410207010fbe16b3e421e1862385470897865e0a1071e21e0196e398470088488a08c9f4bda2190620281446194000813168f10060c4ed1e20065e1ca7c383821710b101cbfe41c1af0e2be5c6cb2005e126834c14101a18885248630000142842c7c3218e3b04040434499c3281840e0ad85083b0c8016185c09289150aa814480843898815880a4e860620110128162042c43c3800a870cf6181c367025e053868f8240f6c480aa43980266133f70f0001e1801c23ec72628729b0e0609fe3840115407400f404b619f012502a21460a020282808e8503081800c50305100305008783323386601db103f0c6003808dcb091ad902a0640103070200a01154870c000a001008e2030800041a5a8c4146c14760b13850083860c0a26fdb141836b0e1fbfe840040ba98ffc20d5336ff061458f0ffff4071c0a24160a1800c80090e1af039e09404ffdc340e043fe1c4007cc780dff708080ff180958fe8808157fff737dfe942ddfe3061e702721670b7fde313c29a4a830d8c3a4ff0017b9038020d1d201618cc0b9c30f0210868d0446144c02c60241b8605c3100ac00284165e085102c26c20b1c3f001050b1de08370de00d7e283c21df202842d0530184124871005bcbfdb4c2c1d036c0042c2d8edb87703a1e0c0aac3815d6fd7a06f702160d000dac08d1bfec07ac5a2912cb604ca997f421c430d823886df0d018120bf80f9090302206a1be1ac027433d5fcfa0c5f963ce08041e0cc3e9df468ba828c10138b9ff501898bd1c7f57f9e2081bf8693619d6e37fec231e82548200f3ffad0b8215f1b4718865e254002619b810986700112c22e1dee0031a0501820302510c204100e302c2ac005091800d0220142002061c41f6fc5020110022e35a00784ba430fff0403ec0140a9e01041a14f8080659f2ff7fc082400bce00c316022986f28e8be085402cb0143dff10100401100703a1b0a7f8080421cb26855031d88a0e86000973d58b4180a18fe82154b7c404258e048bc5dff001fafcbea09077fc64210dd0dffe013098100ddef6981c4bc041aad6880c430fec060586107cbe9ff07dbee0900883ffe076fbc0a00185c2e0800482808003fec0800184fc
end
section
def P8.y51 :Nat:= 0xa808436e0720047214043c045c043e3e041c041c2024c8f82883c220c3529e2f1d40036e1eb89050b866c223f0c400727888cf8a9650082142a58ec820b89078503389792149610b0e142c1620382344c46418421cf508008788830e7f880894882c00964b2c65c1c4044305f438a7ed90c831141910b04043221762dbfe830aa1a689000240b164094181678a856d02328e1f1c40120087813d12a00690c960804285c09a60a11c27b2a102a82cc00b01238e20708dd6c200184a70509213da242102c0815d027215fe38c0350d60481ed88e058690020f0e7fe00fc1208503c82d800fb899d822400b90022b0e5ffe0c2830a1c1fffd010706cb318650148809343181041312a0101e9a0601b02a06300b0f01646a14742a54106d320101080e0a1c34163b0a140c480009f81000a0604421b61441408040cb00435800586100a06141270e24290bbf6c5073dc11c865f2c0428c009cb40136ff61101ab870fffe41180a24160a180428009550a1c14421a003ac31d4f4928c0412030d0004021fb84040460ad0588013087f07e0c2590f1012205913feef57bce60aa82a21dc0134314c842a865fda0806420070c06082c21d3c37fc0503f0e1ba0b3761602083bc2f4007432b86fd908d6042e39800f015502164163da1fe02018504e858340dff83900d7874002c149f61034a1c0bff80401afe02401305304b858828fe604081960f90bd90d419802020a1c0aeb7e7cff82810eff9204f09d5869fd001fedef062b781fc188ea09681c50f8140220ca597f421b430ad0b7f9fb05fb03fffa03fe1c07c84e0c140a80ce144284c62a821462dc311687ffec060a068b9a1ec14422b0e7808a638feaff3c41037f0d2b43262d04a9ecff5a17042a40c30b5b8bfeb04824c92cf4087153d1266142ca90893d02381a3005024ffc1092184005855800a123001a044c2bc004332c10dc67000d1c8088803f053e82138ef0000440208100834b017ffff81049431867cbfd10030c58096828a3a2f82150925c70f7fc40500440180d8e9415ff1107ffe0eff7ffe020fd7f4120210fffc011090140c763bfc0400985c8a23bf23b1e8241dff20e1b43017c7d68c298610408151cc00665ae27137fc708470f77b880e9610010c1007c3e08074ba9fe00182c1a0a002808080800984c08001fd87c3dff040a080fc
end
section
def P8.y53 :Nat:= 0x1100bd0c1e082502cbc44304430386022010140004086980838447c815483ec20588060a105041518108423e404231e04847c418520470e861870ff0099010f31310114f1440242848400401518e101709140e3418282810a09110a0210910182be0f8001a1a858843d2c83c012e8e4f0db3b362c221e4585ce1c801c31544392eff200c478e473c3361c80128506026b0c0007619000147471acf1c282b60958588081f96136163a1880040cfa00d9084a964002224404b105000272057e7a00958eca88a3702150ca028085030ac0050e3b1436ee83080f7870801bbfbe202ef0ee0034a1c3f7fd020725051b0a1a04de19800a05270a2b0d6208642b7c100c0c0c901c32038060c862005f0c4a182c14312810e0a010c9c294001810c9ed8510400a062a06101a06600a16100741b0c6040542c36485b61fb76548511a1180221216216163fea207c480408005528604a0ae2090128110c73c1087bfca0032701028ff47800a3a017c1fc40231142b400430464388215ffbbd5ef388120530ac08739fff92418b0e3e41c4011d4334ff880a0c387dfef0c3790f20041e1f800c4c3eff044e8e05fd9100f0cbe18800c243bd820e70b1eb1e5823c07f4306243f97ff800c2f0214140809fa387770200870900c34f020c287c001a4177fa10361bff81fc5081c380df405e2641fffb0a0598e3bebfaf11c4b2dfa1afb4007838186d383f0623b82580bc36d020c2873002290e5e1bec0f685020550003061002bad18122377f81a0818300f709c16298765aeafb3c060804643c020efe81f5058325c50660bc6cffaa0540240223f0ef57bbe03e0207d200380ea1a468feb7efd0bff810202c10a0270ee7f10067ec1a2e286304e2f0257425c31e7ffda16ffa96631ad00ad3c38297893d021f1a0204bb1d1869c02201050a130d20077fe3004095093d82028630036443e1b0003e3380100a107d80a0807f2c1a140208165ac024477feff810483e6180e86296cca0957effe080244651c5cfe8209d0a3e1f0201dfefffce1f090e96ef7b0c510df90b84284428be3f2ffc04b24c1c437df85c0a2a0a510cee1a3024007f3d2da8200421fff800f078281aad67f8080572b8201a6d382005b2fe05050d8c04000c2e169a091a78b4bff07ebfa080098ca09072b1bfe0101004c29ffa8
end
end
end
end
