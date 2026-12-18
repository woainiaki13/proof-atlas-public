import Conjectures.Erdos.P811V2.BatchI6
import Conjectures.Erdos.P811V2.BatchBU
import Conjectures.Erdos.P811V2.M62
import Mathlib.Analysis.Convex.Birkhoff
import Conjectures.Erdos.P811V2.M27
import Conjectures.Erdos.P811V2.BatchEz
section
section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
namespace dL
lemma dLq:zY c9=true:=by
  have h:c9.primary.stateChunks.toList= [a7C,a7D,a7E,a7F,a7G,a7H,a7I,a7J,a7K,a7L,a1O,a1P,a1Q,a1R,a1S,a1T,a1U,a1V,a1W,a1X,a1Y,a1Z,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a2a,a2b,a2c,a2d,a2e,a2f,a2g,a2h,a2i,a2j,a2k,a2l,a2m,a2n,a2o,a2p,a2q,a2r,a2s,a2t]:=rfl
  rw [zY,h]
  simp only [eow,List.all_cons,List.all_nil,dMh,dMi,dMj,dMk,dMl,dMm,dMn,dMo,dMp,dMq,dyM,dyN,dyO,dyP,dyQ,dyR,dyS,dyT,dyU,dyV,dyW,dyX,dyY,dyZ,dz0,dz1,dz2,dz3,dz4,dz5,dz6,dz7,dz8,dz9,dza,dzb,dzc,dzd,dze,dzf,dzg,dzh,dzi,dzj,dzk,dzl,dzm,dzn,dzo,dzp,dzq,dzr,Bool.and_self]
lemma dLo: zY i6= true:= by
  have h: i6.primary.stateChunks.toList= [a7i,a7j,a7k,a7l,a7m,a7n,a7o,a7p,a7q,a7r,a1A,a1B,a1C,a1D,a1E,a1F,a1G]:= rfl
  rw [zY,h]
  simp only [eou,List.all_cons,List.all_nil,dLX,dLY,dLZ,dM0,dM1,dM2,dM3,dM4,dM5,dM6,dyw,dyy,dyA,dyB,dyC,dyD,dyE,Bool.and_self]
lemma dLr: zY bU= true:= by
  have h: bU.primary.stateChunks.toList= [a7M,a7N,a7O,a7P,a7Q,a7R,a7S,a7T,a7U,a7V,a2u,a2v,a2w,a2x,a2y,a2z,a2A,a2B,a2C,a2D,a2E,a2F,a2G,a2H,a2I,a2J,a2K,a2L,a2M,a2N,a2O,a2P,a2Q,a2R,a2S,a2T,a2U,a2V,a2W,a2X,a2Y,a2Z,a30,a31,a33,a34,a35,a36,a37,a38,a39,a3a]:= rfl
  rw [zY,h]
  simp only [eox,List.all_cons,List.all_nil,dMr,dMs,dMt,dMu,dMv,dMw,dMx,dMy,dMz,dMA,dzs,dzt,dzu,dzv,dzw,dzy,dzz,dzA,dzB,dzC,dzD,dzE,dzF,dzG,dzH,dzI,dzJ,dzK,dzL,dzM,dzN,dzO,dzP,dzQ,dzR,dzS,dzT,dzU,dzV,dzW,dzX,dzY,dzZ,dA0,dA1,dA2,dA3,dA4,dA5,dA6,dA7,dA8,Bool.and_self]
lemma dLp: zY i7= true:= by
  have h: i7.primary.stateChunks.toList= [a7s,a7t,a7u,a7v,a7w,a7x,a7y,a7z,a7A,a7B,a1H,a1I,a1J,a1K,a1L,a1M,a1N]:= rfl
  rw [zY,h]
  simp only [eov,List.all_cons,List.all_nil,dM7,dM8,dM9,dMa,dMb,dMc,dMd,dMe,dMf,dMg,dyF,dyG,dyH,dyI,dyJ,dyK,dyL,Bool.and_self]
end dL
end
end
open Bool renaming true_and → Z4, and_eq_true → Z5
open Equiv renaming Perm → Z9, ofBijective → ZA, refl → ZB
open Fin renaming snoc → ZC
open Finset renaming mem_map → Zz5
open List renaming not_mem_nil → Zz9, mem_cons → Zza, all_cons → Zzb, all_nil → Zzc, mem_cons_self → Zzd
open Nat renaming testBit_lt_two_pow → Zzf, pow_le_pow_right → Zzg, eq_of_testBit_eq → Zzi, le_of_not_gt → Zzj
open aY renaming paletteRows → zPR
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abp
def grid:Data:= ⟨1093,4144,[[0,4,3],[0,5,0],[1,4,3],[1,5,0],[2,3,4],[3,2,1],[4,1,2],[5,0,5]],920⟩
def groups:List GZ:= [
  ⟨0,1,0,[300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331]⟩,⟨0,1,1,[332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363]⟩]
def choices:List Choice:= [
  ⟨300,0,1,(9000,2049)⟩,⟨301,0,1,(16388,4874)⟩,⟨302,0,1,(8322,19460)⟩,⟨303,0,1,(4354,1093)⟩,⟨304,0,1,(2117,8322)⟩,⟨305,0,1,(4784,1025)⟩,⟨306,0,1,(19460,8322)⟩,⟨307,0,1,(1025,4784)⟩,⟨308,0,1,(8232,19520)⟩,⟨309,0,1,(4874,1025)⟩,⟨310,0,1,(19520,4144)⟩,⟨311,0,1,(9000,16448)⟩,⟨312,0,1,(19520,8232)⟩,⟨313,0,1,(19460,4354)⟩,⟨314,0,1,(16448,4784)⟩,⟨315,0,1,(1025,4874)⟩,⟨316,0,1,(16448,9000)⟩,⟨317,0,1,(8232,2117)⟩,⟨318,0,1,(4144,1093)⟩,⟨319,0,1,(2117,8232)⟩,⟨320,0,1,(4144,19520)⟩,⟨321,0,1,(4874,16388)⟩,⟨322,0,1,(2049,9000)⟩,⟨323,0,1,(8322,2117)⟩,⟨324,0,1,(1093,4144)⟩,⟨325,0,1,(4784,16448)⟩,⟨326,0,1,(16388,8850)⟩,⟨327,0,1,(2049,8850)⟩,⟨328,0,1,(4354,19460)⟩,⟨329,0,1,(1093,4354)⟩,⟨330,0,1,(8850,2049)⟩,⟨331,0,1,(8850,16388)⟩,⟨332,0,1,(2120,28704)⟩,⟨333,0,1,(1104,4131)⟩,⟨334,0,1,(4097,1804)⟩,⟨335,0,1,(2888,8193)⟩,⟨336,0,1,(16386,2708)⟩,⟨337,0,1,(28704,2120)⟩,⟨338,0,1,(28704,1104)⟩,⟨339,0,1,(8227,2180)⟩,⟨340,0,1,(1284,4131)⟩,⟨341,0,1,(1804,16386)⟩,⟨342,0,1,(1804,4097)⟩,⟨343,0,1,(2708,16386)⟩,⟨344,0,1,(16386,1804)⟩,⟨345,0,1,(1744,4097)⟩,⟨346,0,1,(16416,1744)⟩,⟨347,0,1,(16416,2888)⟩,⟨348,0,1,(1744,16416)⟩,⟨349,0,1,(1104,28704)⟩,⟨350,0,1,(2180,28674)⟩,⟨351,0,1,(28674,1284)⟩,⟨352,0,1,(8193,2888)⟩,⟨353,0,1,(8193,2708)⟩,⟨354,0,1,(2180,8227)⟩,⟨355,0,1,(1284,28674)⟩,⟨356,0,1,(2888,16416)⟩,⟨357,0,1,(4097,1744)⟩,⟨358,0,1,(2708,8193)⟩,⟨359,0,1,(4131,1104)⟩,⟨360,0,1,(4131,1284)⟩,⟨361,0,1,(8227,2120)⟩,⟨362,0,1,(2120,8227)⟩,⟨363,0,1,(28674,2180)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abp
end
section
open cP bY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abk
def grid:Data:= ⟨1093,12344,[[0,5,0],[0,5,3],[1,4,0],[1,4,3],[2,3,4],[3,2,1],[4,1,2],[5,0,5]],656⟩
def groups:List GZ:= [
  ⟨1,2,1,[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]⟩,⟨1,2,4,[716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747]⟩]
def choices:List Choice:= [
  ⟨684,1,2,(16770,6145)⟩,⟨685,1,2,(6193,16386)⟩,⟨686,1,2,(260,10344)⟩,⟨687,1,2,(16770,9217)⟩,⟨688,1,2,(1104,17280)⟩,⟨689,1,2,(9217,16770)⟩,⟨690,1,2,(646,9217)⟩,⟨691,1,2,(16896,5232)⟩,⟨692,1,2,(774,2120)⟩,⟨693,1,2,(9217,646)⟩,⟨694,1,2,(1104,646)⟩,⟨695,1,2,(5232,132)⟩,⟨696,1,2,(646,1104)⟩,⟨697,1,2,(16386,9257)⟩,⟨698,1,2,(5232,16896)⟩,⟨699,1,2,(9257,132)⟩,⟨700,1,2,(2120,17280)⟩,⟨701,1,2,(132,9257)⟩,⟨702,1,2,(16896,10344)⟩,⟨703,1,2,(260,6193)⟩,⟨704,1,2,(10344,260)⟩,⟨705,1,2,(17280,2120)⟩,⟨706,1,2,(17280,1104)⟩,⟨707,1,2,(16386,6193)⟩,⟨708,1,2,(9257,16386)⟩,⟨709,1,2,(10344,16896)⟩,⟨710,1,2,(2120,774)⟩,⟨711,1,2,(6193,260)⟩,⟨712,1,2,(6145,16770)⟩,⟨713,1,2,(774,6145)⟩,⟨714,1,2,(132,5232)⟩,⟨715,1,2,(6145,774)⟩,⟨716,1,2,(9000,2052)⟩,⟨717,1,2,(1093,656)⟩,⟨718,1,2,(4402,2052)⟩,⟨719,1,2,(4402,16385)⟩,⟨720,1,2,(776,19520)⟩,⟨721,1,2,(8322,19457)⟩,⟨722,1,2,(4784,1028)⟩,⟨723,1,2,(19457,4354)⟩,⟨724,1,2,(16385,4402)⟩,⟨725,1,2,(19520,776)⟩,⟨726,1,2,(16385,8362)⟩,⟨727,1,2,(2052,9000)⟩,⟨728,1,2,(1093,8322)⟩,⟨729,1,2,(776,2117)⟩,⟨730,1,2,(9000,16448)⟩,⟨731,1,2,(8362,1028)⟩,⟨732,1,2,(16448,4784)⟩,⟨733,1,2,(2052,4402)⟩,⟨734,1,2,(8322,1093)⟩,⟨735,1,2,(656,1093)⟩,⟨736,1,2,(16448,9000)⟩,⟨737,1,2,(1028,4784)⟩,⟨738,1,2,(4354,2117)⟩,⟨739,1,2,(19457,8322)⟩,⟨740,1,2,(2117,776)⟩,⟨741,1,2,(656,19520)⟩,⟨742,1,2,(19520,656)⟩,⟨743,1,2,(8362,16385)⟩,⟨744,1,2,(1028,8362)⟩,⟨745,1,2,(2117,4354)⟩,⟨746,1,2,(4784,16448)⟩,⟨747,1,2,(4354,19457)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abk
end
section
open Filter Finset MeasureTheory
open dD bY eW eD d5
namespace Kr
def wO (e:Z9 Col) (r:Z9 (Fin 3)) :
    Z9 (Words 3) where
  toFun q a:=e (q (r a))
  invFun q a:=e.symm (q (r.symm a))
  left_inv q:=by funext a; simp
  right_inv q:=by funext a; simp
def nC (e:Z9 Col) (r:Z9 (Fin 3)) (s:Finset (Words 3)) :
    Finset (Words 3):=s.map (wO e r).toEmbedding
private lemma avR (e:Z9 Col) (r:Z9 (Fin 3))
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
lemma EK (e:Z9 Col) (r:Z9 (Fin 3))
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
private def wM (r:Z9 (Fin 3)) (p:Profile 3):Profile 3:=
  fun q=>p (q ∘ r.symm)
def alH (e:Z9 Col) (r:Z9 (Fin 3)) (p:Profile 3):Profile 3:=
  j7 e 3 (wM r p)
lemma aVn (e:Z9 Col) (r:Z9 (Fin 3)) (p:Profile 3) :
    support (alH e r p)=nC e r (support p):=by
  ext q
  constructor
  · intro h
    simp only [nC,Zz5]
    refine ⟨(wO e r).symm q,mem_support.mpr ?_,by simp⟩
    have hh:=mem_support.mp h
    change (0: ℝ)< (p ((wO e r).symm q): ℝ) at hh
    exact hh
  · intro h
    obtain ⟨u,hu,rfl⟩ :=Finset.mem_map.mp h
    apply mem_support.mpr
    change (0: ℝ)< (p ((wO e r).symm (wO e r u)): ℝ)
    simpa only [Equiv.symm_apply_apply] using mem_support.mp hu
private def aAB (r:Z9 (Fin 3)):Profile 3 ≃ᵐ Profile 3 where
  toFun:=wM r
  invFun:=wM r.symm
  left_inv p:=by funext q; simp [wM,Function.comp_def]
  right_inv p:=by funext q; simp [wM,Function.comp_def]
  measurable_toFun:=Measurable.of_eval fun q=>measurable_pi_apply (q ∘ r.symm)
  measurable_invFun:=Measurable.of_eval fun q=>measurable_pi_apply (q ∘ r)
lemma aLM {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (e:Z9 Col) (r:Z9 (Fin 3)) {s:Finset (Words 3)}
    (live:c7 μ 3 {p | support p=s} ≠ 0) :
    c7 (l6 e μ) 3 {p | support p=nC e r s} ≠ 0:=by
  let e0:Z9 Col:=ZB _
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
end Kr
namespace Dt
open Kr
def rotate (sw:Bool):Z9 (Fin 3):=if sw then Equiv.swap 0 1 else ZB _
abbrev aLQ (e:Z9 Col) (r:Z9 (Fin 3)):Words 3→Words 3:=
  wO e r
lemma a8Q (e:Z9 Col) (r:Z9 (Fin 3))
    (p:Profile 3) (q:Words 3):q∈nC e r (support p) ↔
    ∃ w∈support p,aLQ e r w=q:=Zz5
def DU (e:Z9 Col) (J I:Finset Col):Prop:=
  ∀ a b:Col,(decide (e a∈I) == decide (e b∈I)) =
    (decide (a∈J) == decide (b∈J))
lemma b2Q {J:Finset Col} (q:Words 3) (h:jW J 0 1 q=true) :
    jW J 1 2 q=jW J 0 2 q:=by
  have equal:decide (q 0∈J)=decide (q 1∈J):=beq_iff_eq.mp h
  unfold jW
  rw [equal]
private lemma cMH {J:Finset Col} (q:Words 3) (a b:Fin 3) :
    jW J a b q=jW J b a q:=by
  unfold jW
  cases decide (q a∈J) <;> cases decide (q b∈J) <;> rfl
private lemma aL0 {e:Z9 Col} {J I:Finset Col}
    (hp:DU e J I) (r:Z9 (Fin 3)) (q:Words 3) (a b:Fin 3) :
    jW I a b (aLQ e r q)=jW J (r a) (r b) q:=
  hp (q (r a)) (q (r b))
lemma Xm {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (e:Z9 Col)
    {J I:Finset Col} (hpres:DU e J I) (sw:Bool)
    {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT (c7 μ 3) s J true p)
    {m u v m' u' v' :Nat} (hm:b9 s 0 1=m)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (rm:Renames m m' e) (ru:Renames u u' e) (rv:Renames v v' e)
    (bm:m' < 32768) (bu:u' < 32768) (bv:v' < 32768) :
    ∃ (_:Laws ε (l6 e μ)) (p' :Profile 3),
      gT (c7 (l6 e μ) 3) (support (project 2 p')) I true p' ∧
      support p' = nC e (rotate sw) (support p)∧
      b9 (support (project 2 p')) 0 1=m' ∧
      b9 (support p') 0 2=(if sw then v' else u')∧
      b9 (support p') 1 2=(if sw then u' else v'):=by
  let r:=rotate sw
  let S:=nC e r (support p)
  have laws' :=m9.yZ laws e
  have hlive:c7 (l6 e μ) 3 {q | support q=S} ≠ 0:=
    aLM laws e r entry.live
  obtain ⟨p',hp',huni,htri⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae hlive
    (ae_restrict_of_ae ((laws'.uniform 3).and laws'.triangle))
  change support p' = S at hp'
  have exts:iW (support p') (support (project 2 p')):=r9 p'
  have h01:b9 (support p) 0 1=m:=entry.pairMask01.symm.trans hm
  have hrm:Renames (b9 (support p) (r 0) (r 1)) m' e:=by
    cases sw
    · change Renames (b9 (support p) 0 1) m' e
      rwa [h01]
    · change Renames (b9 (support p) 1 0) m' e
      rwa [a5Q _ 1 0,h01]
  have mask01:b9 (support p') 0 1=m' :=
    hp'.symm ▸ EK e r _ 0 1 m' bm hrm
  have mask02:b9 (support p') 0 2=(if sw then v' else u'):=by
    rw [hp']
    change b9 (nC e r (support p)) 0 2=_
    cases sw
    · apply EK e r _ 0 2 u' bu
      change Renames (b9 (support p) 0 2) u' e
      rwa [hu]
    · apply EK e r _ 0 2 v' bv
      change Renames (b9 (support p) 1 2) v' e
      rwa [hv]
  have mask12:b9 (support p') 1 2=(if sw then u' else v'):=by
    rw [hp']
    change b9 (nC e r (support p)) 1 2=_
    cases sw
    · apply EK e r _ 1 2 v' bv
      change Renames (b9 (support p) 1 2) v' e
      rwa [hv]
    · apply EK e r _ 1 2 u' bu
      change Renames (b9 (support p) 0 2) u' e
      rwa [hu]
  have hp01:b9 (support (project 2 p')) 0 1=b9 (support p') 0 1:=by
    apply yI (gJ _ _ _) (gJ _ _ _)
    intro a b
    apply Bool.eq_iff_iff.mpr
    simp only [gP,lJ exts]
  have same_new (q:Words 3) (hq:q∈support p'):jW I 0 1 q=true:=by
    have hview:q∈nC e r (support p):=by
      change q∈S
      rwa [← hp']
    obtain ⟨w,hw,rfl⟩ :=(a8Q e r p q).1 hview
    rw [aL0 hpres]
    have hs:=(entry.grid w hw).2
    cases sw
    · exact hs
    · exact (cMH w 1 0).trans hs
  have exists_new (b:Bool) (h : ∃ q∈support p,jW J 0 2 q=b) :
      ∃ q∈support p',jW I 0 2 q=b:=by
    obtain ⟨w,hw,hw'⟩ :=h
    refine ⟨aLQ e r w,hp'.symm ▸ (a8Q e r p _).2 ⟨w,hw,rfl⟩,?_⟩
    rw [aL0 hpres]
    cases sw
    · exact hw'
    · exact (b2Q w (entry.grid w hw).2).trans hw'
  refine ⟨laws',p',⟨?_,exts,huni,tq htri,?_,hp01,
    exists_new true entry.agree,exists_new false entry.disagree⟩,hp',hp01.trans mask01,mask02,mask12⟩
  · rw [hp']
    exact hlive
  · exact fun q hq=> ⟨a8K exts q hq,same_new q hq⟩
end Dt
end
section
open cP bY
end
section

end
section
end
section

end
section
open cP bY
end
section
end
section
namespace aY
open Finset MeasureTheory eD bY eW d5 dD
open jG cP bF gX.lO
open f9
open bF.Recursive (b9C)
private lemma dXf {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    {caps:Set Nat} {nP:CZ} (valid:Valid μ keyOf (tracked caps nP))
    {S:Finset (Words 3)} (live:c7 μ 3 {p | support p=S} ≠ 0)
    {d:cP.Data} {L:QW} (i:Fin d.pts.length) (l:Col)
    (hs:L.source= .anchor (cP.base i) (cP.foot d i l))
    (hr:L.rootLits= [])
    (realize : ∀ p:Profile 4,iW (support p) S→
      ZC (cP.triple d i) l∈support p→
      og μ keyOf (tracked caps nP) p→
      ∃ v:Nat→Bool,Sat v L.inner∧v (cP.foot d i l)=true) :
    Models (mJ d S) L:=by
  intro hguard
  have hroot:=hguard (cP.base i,true) (by simp [hs,Source.guard])
  have hcell:cP.triple d i∈S:=(w8 d S i).1 hroot
  obtain ⟨p,hS,hp,hgood⟩ :=Jh laws valid live hcell l
  obtain ⟨v,hv,hfoot⟩ :=realize p hS hp hgood
  refine ⟨v,hv,by simp [hr],?_⟩
  intro x hx
  simp only [hs,Source.extra,List.mem_singleton] at hx
  exact hx.symm ▸ hfoot
def permissive:CZ:=fun _=>some [(32767,32767)]
private lemma eFO {u:Nat} (h:u< 32768):kT u 32767:=by
  change u &&& 32767=u
  apply Zzi
  intro i
  by_cases hi:i< 15
  · have hb: (32767:Nat).testBit i=true:=by
      change (2^15-1:Nat).testBit i=true
      exact (Nat.testBit_two_pow_sub_one 15 i).trans (decide_eq_true hi)
    simp [hb]
  · have hpow: (2:Nat)^15≤2^i:=Zzg (by decide) (by omega)
    have hb:u.testBit i=false:=Zzf (lt_of_lt_of_le h hpow)
    simp [hb]
lemma cTf {μ:Dist} (hc:iE μ jg) :
    Valid μ keyOf (tracked jg permissive):=by
  refine ⟨hc,Filter.Eventually.of_forall (fun p key h=> ?_)⟩
  have ha:key.left< 32768:=h.2.1 ▸ gJ (support p) 0 2
  have hb:key.right< 32768:=h.2.2.1 ▸ gJ (support p) 1 2
  intro choices hc0
  change some [(32767,32767)]=some choices at hc0
  cases hc0
  exact ⟨(32767,32767),by simp,eFO ha,eFO hb⟩
private lemma e9w {m:Nat} (h:n8.testBit m=false):m ∉ jg:=
  fun e=>Bool.false_ne_true (h.symm.trans (zU e))
inductive vQ (c:jP)
  | someRule (r:dH c)
  | lateForbidden (a:Fin 3) (es:List (Fin 15))
  | lateTwo (i j:Fin c.grid.pts.length) (l k:Col)
def vQ.clause {c:jP}:vQ c→Clause
  | .someRule h=>h.clause
  | .lateForbidden a es=>axk c.grid a es
  | .lateTwo i j l k=> [(foot c.grid i l,false),(foot c.grid j k,false)]
def vQ.ok {c:jP}:vQ c→Bool
  | .someRule h=>h.ok
  | .lateForbidden _ es=> !(n8.testBit (dW (es.map Fin.val)))
  | .lateTwo i j l k=> !(n8.testBit (footprint (ZC (triple c.grid i) l)
      (ZC (triple c.grid j) k)))
lemma eES {c:jP} {p:Profile 4} {s:Finset (Words 3)}
    {μ:Dist} (shape:Shape c.grid s) (exts:iW (support p) s)
    (acc:og μ keyOf (tracked jg permissive) p)
    (inputs:b9C c s permissive) (hint:vQ c) (ok:hint.ok=true) :
    bF.pU (kB c.grid (support p) c.roles) hint.clause:=by
  cases hint with
  | someRule h=>exact aAA shape exts acc inputs.groups inputs.lookups inputs.oldMasks h ok
  | lateForbidden a es=>
    exact WT (R:=c.roles) a es (r8 _)
      (QD acc a) (e9w (by simpa [vQ.ok] using ok)) (fun e _=>c.link a e)
  | lateTwo i j l k=>
    exact a67 (Dm (r8 _) acc)
      i j l k (by rw [BW i l (c.foot i l)]; exact id)
      (by rw [BW j k (c.foot j k)]; exact id) (e9w (by simpa [vQ.ok] using ok))
def qd.plan (r:qd):jP:= ⟨r.grid,[],[]⟩
private lemma dw4 {r:qd} {s:Finset (Words 3)} (hs:Shape r.grid s) :
    b9C r.plan s permissive:=by
  refine ⟨hs,?_,?_,?_⟩ <;> intro i <;> exact (Nat.not_lt_zero _ i.isLt).elim
def abY (d:Data) (a b c:Col):Bool:=
  ((a == b) || adj d.m a b) && ((a == c) || adj d.u a c) && ((b == c) || adj d.v b c)
def gN (d:Data):Prop:= ∀ a b c:Col,abY d a b c=true→
  ∃ i:Fin d.pts.length,triple d i 0=a∧triple d i 1=b∧triple d i 2=c
instance (d:Data):Decidable (gN d):=by
  unfold gN
  infer_instance
private lemma e8E (i j:Nat):sP i j=sP j i:=by
  simp only [sP,min_comm i j,max_comm i j]
lemma e4y {ρ:Measure (Profile 3)} {S:Finset (Words 2)} {p:Profile 3}
    {d k:Col} {allowed:Nat→Prop} (h:Entry ρ S d k allowed p)
    {r:qd} (complete:gN r.grid)
    (hm:b9 S 0 1=r.grid.m)
    (hu:b9 (support p) 0 2=r.grid.u)
    (hv:b9 (support p) 1 2=r.grid.v) :
    Shape r.grid (support p):=by
  refine ⟨?_,?_⟩
  · intro q hq
    obtain ⟨a,b,c⟩ :=h.grid q hq
    have good (m:Nat) (x y:Col) (hh:x=y∨adjacent m x y=true) :
        ((x == y) || adj m x y)=true:=by
      simpa [Bool.or_eq_true,awz] using hh
    have hh:abY r.grid (q 0) (q 1) (q 2)=true:=by
      simp only [abY,Z5]
      exact ⟨⟨good _ _ _ (hm ▸ a),good _ _ _ (hu ▸ b)⟩,good _ _ _ (hv ▸ c)⟩
    obtain ⟨i,h0,h1,h2⟩ :=complete _ _ _ hh
    refine ⟨i,funext fun j=> ?_⟩
    have hb : ∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
    rcases hb j with rfl | rfl | rfl <;> assumption
  · intro a b hlt e he
    have mask:b9 (support p) a b=e4 r.grid a b:=by
      have hb : ∀ a b:Fin 3,a< b→(a=0∧b=1)∨(a=0∧b=2)∨(a=1∧b=2):=by decide
      rcases hb a b hlt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (aaT h).trans hm
      · exact hu
      · exact hv
    have ix : ∀ z:Fin 15,(picked z).1< (picked z).2∧
        jB (picked z).1 (picked z).2=z.val∧sP (picked z).1.val (picked z).2.val=z.val:=by decide
    obtain ⟨hlt',hb,hx⟩ :=ix e
    have hadj:adjacent (b9 (support p) a b) (picked e).1 (picked e).2=true:=by
      simpa [adjacent,mask,hb,hlt'.ne,JO] using he
    rcases ((gP (support p) a b _ _).mp hadj).2 with ⟨q,hq,h0,h1⟩ | ⟨q,hq,h0,h1⟩
    · exact ⟨q,hq,by simpa only [h0,h1] using hx⟩
    · exact ⟨q,hq,by simpa only [h0,h1,e8E] using hx⟩
lemma z6 {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (hc:iE μ jg)
    {S:Finset (Words 2)} {p:Profile 3} {d k:Col}
    (h:Entry (c7 μ 3) S d k (· ∈jg) p)
    {r:qd} (ok:r.check=true) (complete:gN r.grid)
    (hm:b9 S 0 1=r.grid.m) (hu:b9 (support p) 0 2=r.grid.u)
    (hv:b9 (support p) 1 2=r.grid.v)
    (i:Fin r.grid.pts.length) (j:Col) (hi:i.val=r.point) (hj:j.val=r.color)
    (point:triple r.grid i=ZC ![d,d] k)
    (hints:Fin r.prem→vQ r.plan)
    (checks : ∀ z,(hints z).ok=true∧(hints z).clause=r.JL.clause z):False:=by
  have shape:=e4y h complete hm hu hv
  have hp:triple r.grid i∈support p:=point.symm ▸ h.diagonal
  let v:=mJ r.grid (support p)
  apply eER (v:=v) ok ?_ ?_
  · refine dXf laws (cTf hc) h.live i j ?_ rfl ?_
    · simp [qd.loss,qd.lit,hi,hj]
    intro p4 he h4 ha
    refine ⟨kB r.grid (support p4) r.plan.roles, ?_,?_⟩
    · intro c hcc
      obtain ⟨z,hz,rfl⟩ :=List.mem_map.mp hcc
      let zz:Fin r.prem:= ⟨z,List.mem_range.mp hz⟩
      rw [← (checks zz).2]
      exact eES shape he ha (dw4 shape) (hints zz) (checks zz).1
    · rw [BW i j (r.plan.foot i j)]
      exact (zV r.grid (support p4) i j).2 h4
  · have e:v (base i)=true:=(w8 _ _ _).2 hp
    simpa [base,hi] using e
end aY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abq
def grid:Data:= ⟨4,8850,[[0,5,0],[0,5,3],[1,4,1],[2,3,2],[3,2,0],[3,2,3],[4,1,4],[5,0,5]],656⟩
def groups:List GZ:= [
  ⟨0,1,0,[300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317]⟩,⟨0,1,1,[318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335]⟩,⟨1,2,1,[]⟩]
def choices:List Choice:= [
  ⟨300,0,1,(4784,1024)⟩,⟨301,0,1,(8850,4)⟩,⟨302,0,1,(17041,8)⟩,⟨303,0,1,(4144,1088)⟩,⟨304,0,1,(64,4784)⟩,⟨305,0,1,(8850,2048)⟩,⟨306,0,1,(2052,8322)⟩,⟨307,0,1,(1088,4144)⟩,⟨308,0,1,(1024,4784)⟩,⟨309,0,1,(8322,2052)⟩,⟨310,0,1,(4784,64)⟩,⟨311,0,1,(2048,8850)⟩,⟨312,0,1,(16897,264)⟩,⟨313,0,1,(8,17041)⟩,⟨314,0,1,(17041,256)⟩,⟨315,0,1,(256,17041)⟩,⟨316,0,1,(4,8850)⟩,⟨317,0,1,(264,16897)⟩,⟨318,0,1,(17041,8)⟩,⟨319,0,1,(1104,4128)⟩,⟨320,0,1,(32,1744)⟩,⟨321,0,1,(4096,1744)⟩,⟨322,0,1,(1744,4096)⟩,⟨323,0,1,(1744,32)⟩,⟨324,0,1,(17041,256)⟩,⟨325,0,1,(4128,1104)⟩,⟨326,0,1,(8192,2708)⟩,⟨327,0,1,(2708,2)⟩,⟨328,0,1,(16897,264)⟩,⟨329,0,1,(2708,8192)⟩,⟨330,0,1,(8,17041)⟩,⟨331,0,1,(256,17041)⟩,⟨332,0,1,(2180,8194)⟩,⟨333,0,1,(8194,2180)⟩,⟨334,0,1,(264,16897)⟩,⟨335,0,1,(2,2708)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abq
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW F9
namespace dL
lemma bgh {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (S:Finset (Words 2)) (hm:b9 S 0 1=617)
    (hO:a3x bvW S):c7 μ 2 {p | support p=S}= 0:=by
  exact Cd laws i6 cY4 dLo dXE
    (zD _ _ dXx) dXW 0 1
    aTY.1 aTY.2.1 aTY.2.2 S hm hO
lemma bgi {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (S:Finset (Words 2)) (hm:b9 S 0 1=617)
    (hO:a3x bvX S):c7 μ 2 {p | support p=S}= 0:=by
  exact Cd laws i7 cY5 dLp dXF
    (zD _ _ dXy) dXX 0 1
    aTZ.1 aTZ.2.1 aTZ.2.2 S hm hO
lemma coC {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=617}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=617:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,huni⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hmask:b9 (support p) 0 1=617:=(gC p).trans hm
  obtain ⟨f,hf,hfit⟩ :=cfF
    (aoV p hm huni dwp dRv) [0] djC elM e6k
    ⟨0,Zzd,cIW _⟩
  have hcase:=e8M hf
  rcases hcase with he | he | he | he
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgh laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgh laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgi laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgi laws)
end dL
end
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW F9
namespace dL
lemma bgj {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (S:Finset (Words 2)) (hm:b9 S 0 1=760)
    (hO:a3x bvY S):c7 μ 2 {p | support p=S}= 0:=by
  exact Cd laws c9 cY6 dLq dXG
    (zD _ _ dXz) dY0 0 4
    aU0.1 aU0.2.1 aU0.2.2 S hm hO
lemma bgk {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (S:Finset (Words 2)) (hm:b9 S 0 1=760)
    (hO:a3x bvZ S):c7 μ 2 {p | support p=S}= 0:=by
  exact Cd laws bU cY7 dLr dXH
    (zD _ _ dXA) dY1 0 4
    aU1.1 aU1.2.1 aU1.2.2 S hm hO
lemma coD {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=760}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=760:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,huni⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hmask:b9 (support p) 0 1=760:=(gC p).trans hm
  obtain ⟨f,hf,hfit⟩ :=cfF
    (aoV p hm huni dwq dRw) [0] djD elN e6l
    ⟨0,Zzd,cIW _⟩
  have hcase:=e8N hf
  rcases hcase with he | he | he | he
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgj laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgj laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgk laws)
  · rw [he] at hfit
    exact BL laws hmask hclass hfit (bgk laws)
end dL
end
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abr
def grid:Data:= ⟨264,16897,[[0,5,4],[1,4,5],[2,3,2],[3,2,3],[4,1,0],[5,0,1]],656⟩
def groups:List GZ:= [
  ⟨0,1,1,[304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321]⟩,⟨1,2,5,[358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375]⟩]
def choices:List Choice:= [
  ⟨304,0,1,(17041,8)⟩,⟨305,0,1,(1104,4128)⟩,⟨306,0,1,(32,1744)⟩,⟨307,0,1,(4096,1744)⟩,⟨308,0,1,(1744,4096)⟩,⟨309,0,1,(1744,32)⟩,⟨310,0,1,(17041,256)⟩,⟨311,0,1,(4128,1104)⟩,⟨312,0,1,(8192,2708)⟩,⟨313,0,1,(2708,2)⟩,⟨314,0,1,(16897,264)⟩,⟨315,0,1,(2708,8192)⟩,⟨316,0,1,(8,17041)⟩,⟨317,0,1,(256,17041)⟩,⟨318,0,1,(2180,8194)⟩,⟨319,0,1,(8194,2180)⟩,⟨320,0,1,(264,16897)⟩,⟨321,0,1,(2,2708)⟩,⟨358,1,2,(4096,26113)⟩,⟨359,1,2,(2048,26113)⟩,⟨360,1,2,(6144,9217)⟩,⟨361,1,2,(17161,128)⟩,⟨362,1,2,(16963,4)⟩,⟨363,1,2,(32,16963)⟩,⟨364,1,2,(776,144)⟩,⟨365,1,2,(16,17161)⟩,⟨366,1,2,(16450,36)⟩,⟨367,1,2,(128,17161)⟩,⟨368,1,2,(16963,32)⟩,⟨369,1,2,(9217,6144)⟩,⟨370,1,2,(26113,4096)⟩,⟨371,1,2,(4,16963)⟩,⟨372,1,2,(144,776)⟩,⟨373,1,2,(36,16450)⟩,⟨374,1,2,(26113,2048)⟩,⟨375,1,2,(17161,16)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abr
end
section
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num
namespace C7
abbrev C:=Fin 6
lemma wX {m n:Nat}
    (h:kT m n) {x y:C} (he:adjacent m x y=true):adjacent n x y=true:=by
  simp only [adjacent,Z5,bne_iff_ne] at he ⊢
  exact ⟨he.1,(l7 m n).mp h _ he.2⟩
private lemma G7 {m n:Nat} (hm:m< 32768)
    (h : ∀ i j,adjacent m i j=true→adjacent n i j=true):kT m n:=by
  apply (l7 m n).mpr
  intro k hk
  by_cases hk' :k< 15
  · let a:Fin 15:= ⟨k,hk'⟩
    obtain ⟨hij,hh⟩ :=jf.Bn a
    have hbit:adjacent m (jf.edge a).1 (jf.edge a).2=true:=by
      simp [adjacent,hij.ne,hh,show a.val=k from rfl,hk]
    have hnew:=h (jf.edge a).1 (jf.edge a).2 hbit
    simpa [adjacent,hij.ne,hh,show a.val=k from rfl] using hnew
  · have hlt:m< 2^k:=hm.trans_le (Zzg (by decide: 0< (2:Nat)) (Zzj hk'))
    simp [Zzf hlt] at hk
private lemma Fz {a b:Nat} (h:kT a b) (hne:a ≠ b) (hb:b< 32768) :
    ∃ i:Fin 15,b.testBit i.val=true∧a.testBit i.val=false:=by
  by_contra hN
  apply hne
  apply Zzi
  intro i
  apply Bool.eq_iff_iff.mpr
  refine ⟨(l7 a b).mp h i,?_⟩
  intro hi
  by_cases hi' :i< 15
  · cases ha:a.testBit i
    · exact False.elim (hN ⟨⟨i,hi'⟩,hi,ha⟩)
    · rfl
  · have hlt:b< 2^i:=hb.trans_le (Zzg (by decide: 0< (2:Nat)) (Zzj hi'))
    simp [Zzf hlt] at hi
private lemma ac6 {a b:Nat} {i:Fin 15} (h:kT a b)
    (hmiss:a.testBit i.val=false):kT a (b ^^^ (1 <<< i.val)):=by
  apply (l7 _ _).mpr
  intro j hj
  have hk:j ≠ i.val:=fun e=>by simp [e,hmiss] at hj
  have hs: (1 <<< i.val).testBit j=false:=by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,hk,Ne.symm hk]
  rw [Nat.testBit_xor,hs]
  simpa using (l7 a b).mp h j hj
lemma euT : ∀ m∈Nd, ∀ i:Fin 15,m.testBit i.val=true→
    ((drop m i).1∈ [662,684,920,1884,5905]∨
      (drop m i).1∈Nd∧(drop m i).1< m)∧
      JX (m ^^^ (1 <<< i.val)) (drop m i).1 (drop m i).2:=
  cHn
private lemma aYe {m:Nat} (h:m∈ [662,684,920,1884,5905]):m< 32768:=by
  simp only [Zza,Zz9,or_false] at h
  omega
private lemma djY {m:Nat} (h:m∈Nd):m< 32768:=by
  simp only [Nd,Zza,Zz9,or_false] at h
  omega
def Avoids (s:Nat):Prop:= ∀ m∈Nd, ¬ ∃ f:C→C,Renames s m f
lemma e0N (p:Profile 2) (hAvoid:Avoids (e4 p)) (m:Nat) :
    (m∈ [662,684,920,1884,5905]∨m∈Nd)→
    (∃ f,JX (e4 p) m f)→
    e4 p∈kC:=by
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    intro hm ⟨f,hf⟩
    rcases hm with ha | hb
    · exact aic (vV p) (aYe ha) ha hf
    · let e:Z9 C:=ZA f ⟨fun i j he=>hf.1 i j he,hf.2.1⟩
      let z:=j7 e 2 p
      let u:=e4 z
      have hu:Renames (e4 p) u e:=qA e p
      have hSub:kT u m:=by
        apply G7 (vV _)
        intro i j hij
        have h₁:adjacent (e4 p) (e.symm i) (e.symm j)=true:=by
          rw [hu.2.2,e.apply_symm_apply,e.apply_symm_apply]
          exact hij
        have h₂:=hf.2.2 _ _ h₁
        change adjacent m (e (e.symm i)) (e (e.symm j))=true at h₂
        simpa only [e.apply_symm_apply] using h₂
      have hNe:u ≠ m:=fun he=>hAvoid m hb ⟨e,he ▸ hu⟩
      obtain ⟨i,hi,hi'⟩ :=Fz hSub hNe (djY hb)
      have hD:=euT m hb i hi
      have hc:=ac6 hSub hi'
      have hE:JX u (drop m i).1 (drop m i).2:=
        ⟨hD.2.1,hD.2.2.1,fun _ _ hj=>hD.2.2.2 _ _ (wX hc hj)⟩
      have hComp:=(Renames.into hu).trans hE
      rcases hD.1 with hGood | ⟨hBad,hLt⟩
      · exact aic (vV p) (aYe hGood) hGood hComp
      · exact ih _ hLt (Or.inr hBad) ⟨_,hComp⟩
lemma d2D {μ:Dist}
    (hEarly:iE μ (m8 [2012,5905,760,684]))
    (hAvoid : ∀ᵐ p ∂(c7 μ 2),Avoids (e4 p)) :
    iE μ kC:=by
  filter_upwards [hEarly,hAvoid] with p hp ho
  obtain ⟨g,hpg,m,hm,f,hf⟩ :=hp
  have hx:m∈ [662,684,920,1884,5905]∨m∈Nd:=by
    simp only [Zza,Zz9,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  exact e0N p ho m hx ⟨f,hf.1,hf.2.1,
    fun i j hh=>hf.2.2 i j ▸ wX hpg hh⟩
end C7
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num C7
namespace vO
lemma aGS {μ:Dist} {seeds:List Nat}
    (hS : ∀ m∈seeds,m< 32768) (h:iE μ (m8 seeds))
    (e:Z9 Col):iE (l6 e μ) (m8 seeds):=by
  change ∀ᵐ p ∂((c7 μ 2).map (j7 e 2)),
    e4 p∈m8 seeds
  apply M6 e 2 (c7 μ 2) h
  intro p hp
  obtain ⟨g,hpg,m,hm,f,hgf⟩ :=hp
  have hE:=qA e p
  have hI:Renames (e4 (j7 e 2 p)) (e4 p) e.symm:=by
    refine ⟨fun i j hh=>e.symm.injective hh,e.symm.surjective,?_⟩
    intro i j
    have hh:=(hE.2.2 (e.symm i) (e.symm j)).symm
    simpa only [e.apply_symm_apply] using hh
  have hN:JX (e4 p) m f:=
    ⟨hgf.1,hgf.2.1,fun i j hh=>hgf.2.2 i j ▸ wX hpg hh⟩
  exact aic (vV _) (hS _ hm) hm ((Renames.into hI).trans hN)
lemma Gb {ε: ℝ} {μ:Dist} (h:Laws ε μ)
    (hs:iE μ (m8 [2012,5905,760,684]))
    (H : ∀ m∈Nd, ∀ ν:Dist,Laws ε ν→
      iE ν (m8 [2012,5905,760,684])→
      c7 ν 2 {p | e4 p=m}= 0) :
    iE μ kC:=by
  have hs' :iE μ (m8 [2012,5905,760,684]):=hs
  have early_bounded : ∀ m∈ [2012,5905,760,684],m< 32768:=by
    intro m hm
    simp only [Zza,Zz9,or_false] at hm
    omega
  have forced (m:Nat) (mBound:m< 32768)
      (hc : ∀ ν:Dist,Laws ε ν→iE ν (m8 [2012,5905,760,684])→
        c7 ν 2 {p | e4 p=m}= 0) :
      ∀ᵐ p ∂(c7 μ 2), ¬ ∃ f:Col→ Col,Renames (e4 p) m f:=by
    have hh (e:Z9 Col):c7 μ 2 {p | Renames (e4 p) m e}= 0:=
      m9.a0I mBound e
        (hc _ (m9.yZ h e) (aGS early_bounded hs' e))
    have hA (e:Z9 Col) : ∀ᵐ p ∂(c7 μ 2), ¬ Renames (e4 p) m e:=by
      apply mem_ae_iff.mpr
      simpa only [Set.compl_setOf,not_not] using hh e
    have huv : ∀ᵐ p ∂(c7 μ 2), ∀ e:Z9 Col, ¬ Renames (e4 p) m e:=
      ae_all_iff.mpr hA
    filter_upwards [huv] with p hp
    rintro ⟨f,hf⟩
    let e:Z9 Col:=ZA f ⟨hf.1,hf.2.1⟩
    exact hp e hf
  have h122:=forced 122 (by decide) (H 122 (by decide))
  have h238:=forced 238 (by decide) (H 238 (by decide))
  have h617:=forced 617 (by decide) (H 617 (by decide))
  have h760:=forced 760 (by decide) (H 760 (by decide))
  have h954:=forced 954 (by decide) (H 954 (by decide))
  have h2012:=forced 2012 (by decide) (H 2012 (by decide))
  apply d2D hs
  filter_upwards [h122,h238,h617,h760,h954,h2012] with p q₁ q₂ q₃ q₄ q₅ q₆
  intro m hm
  simp only [Nd,Zza,Zz9,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact q₁
  · exact q₂
  · exact q₃
  · exact q₄
  · exact q₅
  · exact q₆
end vO
end
end
section
namespace gX.lO
def dVa (p:List Nat) (c:Nat):Nat:=p[c]?.getD 0
def eAi (p:List Nat) (c:Nat):Nat:=
  ((List.range 6).find? (fun i=>dVa p i == c)).getD 0
def e4H (flip:Bool) (j:Nat):Nat:=if flip && j< 2 then 1-j else j
def bkX (p:List Nat) (e:Nat):Nat:=
  let ab:=dS2[e]?.getD (0,0)
  edge (dVa p ab.1) (dVa p ab.2)
def enB (p:List Nat) (flip:Bool) (t:Nat):Nat:=
  if t< 15 then bkX p t
  else if t< 17 then (if flip then 31-t else t)
  else if t< 32 then bkX p (t-17)+ (if flip then 32 else 17)
  else bkX p (t-32)+ (if flip then 17 else 32)
def al0 (p:List Nat) (flip:Bool) (q:Nat × Nat):Nat × Nat:=
  if flip then (xZ p q.2,xZ p q.1)
  else (xZ p q.1,xZ p q.2)
def aCb (p:List Nat) (flip:Bool) (d:Dual):Dual:=
  ⟨(List.range 18).map (fun i=>
      weight d (e4H flip (Nat.mod i 3)) (eAi p (i/3))),
    enB p flip d.tag,d.pairs.map (al0 p flip)⟩
def i9 (d:Dual):Bool:=
  JH.all (fun p=>a66 1880 (aCb p false d) &&
    a66 1880 (aCb p true d))
end gX.lO
end
section
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c35
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(3284,8234),(3284,8235),(3284,12586),(3284,12330),(4784,16449),(4784,16453)]:List (Nat × Nat))):False:=by
  simp only [Zza,Zz9,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPT.jY bRM bRL b4k laws valid entry hm hu hv
  · exact aPU.lanesY 548 12 1 bRO bRN b4l laws valid entry hm hu hv
  · exact aPV.lanesY 710 21 14 bRQ bRP b4m laws valid entry hm hu hv
  · exact row46Excludes laws valid entry hm hu hv
  · exact aPX.lanesY 484 14 1 bRU bRT b4o laws valid entry hm hu hv
  · exact aPY.jY bRW bRV b4p laws valid entry hm hu hv
end bF.j9
end
end
end


set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
open cP bY
namespace bF.j9
def r52xT20:List Nat:=[0x3ddad909786f23b68b23f5c416e46c5b,0x1684b9e0d,0xb87e3684b9e05c2fe0d,0x409fdb6b602c2cdb7,0xd6490985202d44cf]
def r8xPages:Array (Nat × Nat):=r8xPagesp0 ++ r8xPagesp1 ++ r8xPagesp2 ++ r8xPagesp3 ++ r8xPagesp4 ++ r8xPagesp5 ++ r8xPagesp6 ++ r8xPagesp7 ++ r8xPagesp8 ++ r8xPagesp9 ++ r8xPagesp10
def r8xHintWords:Array (Nat × Nat × Nat):=r8xHintWordsp0 ++ r8xHintWordsp1 ++ r8xHintWordsp2
def r8xAt (i:Nat):Clause :=
  let (data, ix):=(r8xPages[i / 24]?).getD (0, 0)
  let j:=Nat.mod i 24
  let lo:=P8.low 12 (ix >>> (12*j))
  let hi:=P8.low 12 (ix >>> (12*(j+1)))
  f5 (P8.words 9 ((hi-lo)/9) (data >>> lo))
def r8xBank:j8.kD := .generated r8xAt
def r8xL:QW:=⟨(Origin.mixed 0 1:Origin ah8).source, f5 [], (List.range 362).map r8xAt⟩
def r8xA:List Lit:=r8xL.source.extra ++ r8xL.rootLits
def r8xHintPage (width count tape:Nat):Array (a8T ah8) :=
  (d7.jU .free [] 1 0 (P8.words width count tape):d7 ah8).hints.toArray
def r8xHints:Array (Array (a8T ah8)) :=
  r8xHintWords.map fun (w,n,t)=>r8xHintPage w n t
def r8xHint (i:Nat):a8T ah8 :=
  (((r8xHints[i / 24]?).getD #[])[Nat.mod i 24]?).getD (.base (.baseColor 0 0))
def r8xLabel (i:Nat):Bool :=
  (r8xHint i).ok && (r8xHint i).clause.all (fun l=>decide (l ∈ r8xAt i))
def r8xB (s n:Nat):Bool:=(List.range' s n).all r8xLabel
theorem r8xL0:r8xB 0 24=true:=XJ
theorem r8xL24:r8xB 24 24=true:=XJ
theorem r8xL48:r8xB 48 24=true:=XJ
theorem r8xL72:r8xB 72 24=true:=XJ
theorem r8xL96:r8xB 96 24=true:=XJ
theorem r8xL120:r8xB 120 24=true:=XJ
theorem r8xL144:r8xB 144 24=true:=XJ
theorem r8xL168:r8xB 168 24=true:=XJ
theorem r8xL192:r8xB 192 24=true:=XJ
theorem r8xL216:r8xB 216 24=true:=XJ
theorem r8xL240:r8xB 240 24=true:=XJ
theorem r8xL264:r8xB 264 24=true:=XJ
theorem r8xL288:r8xB 288 24=true:=XJ
theorem r8xL312:r8xB 312 24=true:=XJ
theorem r8xL336:r8xB 336 24=true:=XJ
theorem r8xL360:r8xB 360 2=true:=XJ
theorem r8xC0:j8.bvp 9 r8xBank r8xA 362 r8xT0=true:=XJ
theorem r8xC5:j8.bvp 9 r8xBank r8xA 367 r8xT5=true:=XJ
theorem r8xC10:j8.bvp 9 r8xBank r8xA 372 r8xT10=true:=XJ
theorem r8xC15:j8.bvp 9 r8xBank r8xA 377 r8xT15=true:=XJ
theorem r8xC20:j8.bvp 9 r8xBank r8xA 382 r8xT20=true:=XJ
theorem r8xC25:j8.bvp 9 r8xBank r8xA 387 r8xT25=true:=XJ
theorem r8xC30:j8.bvp 9 r8xBank r8xA 392 r8xT30=true:=XJ
theorem r8xC35:j8.bvp 9 r8xBank r8xA 397 r8xT35=true:=XJ
theorem r8xC40:j8.bvp 9 r8xBank r8xA 402 r8xT40=true:=XJ
theorem r8xC45:j8.bvp 9 r8xBank r8xA 407 r8xT45=true:=XJ
theorem r8xC50:j8.bvp 9 r8xBank r8xA 412 r8xT50=true:=XJ
theorem r8xC55:j8.bvp 9 r8xBank r8xA 417 r8xT55=true:=XJ
theorem r8xC60:j8.bvp 9 r8xBank r8xA 422 r8xT60=true:=XJ
theorem r8xC65:j8.bvp 9 r8xBank r8xA 427 r8xT65=true:=XJ
theorem r8xC70:j8.bvp 9 r8xBank r8xA 432 r8xT70=true:=XJ
theorem r8xC75:j8.bvp 9 r8xBank r8xA 437 r8xT75=true:=XJ
theorem r8xC80:j8.bvp 9 r8xBank r8xA 442 r8xT80=true:=XJ
theorem r8xC85:j8.bvp 9 r8xBank r8xA 447 r8xT85=true:=XJ
theorem r8xC90:j8.bvp 9 r8xBank r8xA 452 r8xT90=true:=XJ
theorem r8xC95:j8.bvp 9 r8xBank r8xA 457 r8xT95=true:=XJ
theorem r8xC100:j8.bvp 9 r8xBank r8xA 462 r8xT100=true:=XJ
theorem r8xC105:j8.bvp 9 r8xBank r8xA 467 r8xT105=true:=XJ
theorem r8xC110:j8.bvp 9 r8xBank r8xA 472 r8xT110=true:=XJ
theorem r8xC115:j8.bvp 9 r8xBank r8xA 477 r8xT115=true:=XJ
theorem r8xC120:j8.bvp 9 r8xBank r8xA 482 r8xT120=true:=XJ
theorem r8xC125:j8.bvp 9 r8xBank r8xA 487 r8xT125=true:=XJ
theorem r8xC130:j8.bvp 9 r8xBank r8xA 492 r8xT130=true:=XJ
theorem r8xC135:j8.bvp 9 r8xBank r8xA 497 r8xT135=true:=XJ
theorem r8xEnd:j8.EU 9 r8xBank 498 r8xClose r8xA=true:=XJ
theorem r8xLabels (i:Nat) (hi:i<362):r8xLabel i=true:=by
  have cover : ∀ i, 0≤ i→i<362→ r8xLabel i=true:=by
    refine rowRupCover r8xL0 ?_
    refine rowRupCover r8xL24 ?_
    refine rowRupCover r8xL48 ?_
    refine rowRupCover r8xL72 ?_
    refine rowRupCover r8xL96 ?_
    refine rowRupCover r8xL120 ?_
    refine rowRupCover r8xL144 ?_
    refine rowRupCover r8xL168 ?_
    refine rowRupCover r8xL192 ?_
    refine rowRupCover r8xL216 ?_
    refine rowRupCover r8xL240 ?_
    refine rowRupCover r8xL264 ?_
    refine rowRupCover r8xL288 ?_
    refine rowRupCover r8xL312 ?_
    refine rowRupCover r8xL336 ?_
    refine rowRupCover r8xL360 ?_
    intro i lo hi
    omega
  exact cover i (Nat.zero_le i) hi
theorem rup8xRefutes:aBT r8xL:=by
  intro v base ass
  have h0:j8.dG v r8xBank 362:=by
    intro i hi
    exact base _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have h5:=j8.eug ass r8xT0 362 h0 r8xC0
  have h10:=j8.eug ass r8xT5 367 h5 r8xC5
  have h15:=j8.eug ass r8xT10 372 h10 r8xC10
  have h20:=j8.eug ass r8xT15 377 h15 r8xC15
  have h25:=j8.eug ass r8xT20 382 h20 r8xC20
  have h30:=j8.eug ass r8xT25 387 h25 r8xC25
  have h35:=j8.eug ass r8xT30 392 h30 r8xC30
  have h40:=j8.eug ass r8xT35 397 h35 r8xC35
  have h45:=j8.eug ass r8xT40 402 h40 r8xC40
  have h50:=j8.eug ass r8xT45 407 h45 r8xC45
  have h55:=j8.eug ass r8xT50 412 h50 r8xC50
  have h60:=j8.eug ass r8xT55 417 h55 r8xC55
  have h65:=j8.eug ass r8xT60 422 h60 r8xC60
  have h70:=j8.eug ass r8xT65 427 h65 r8xC65
  have h75:=j8.eug ass r8xT70 432 h70 r8xC70
  have h80:=j8.eug ass r8xT75 437 h75 r8xC75
  have h85:=j8.eug ass r8xT80 442 h80 r8xC80
  have h90:=j8.eug ass r8xT85 447 h85 r8xC85
  have h95:=j8.eug ass r8xT90 452 h90 r8xC90
  have h100:=j8.eug ass r8xT95 457 h95 r8xC95
  have h105:=j8.eug ass r8xT100 462 h100 r8xC100
  have h110:=j8.eug ass r8xT105 467 h105 r8xC105
  have h115:=j8.eug ass r8xT110 472 h110 r8xC110
  have h120:=j8.eug ass r8xT115 477 h115 r8xC115
  have h125:=j8.eug ass r8xT120 482 h120 r8xC120
  have h130:=j8.eug ass r8xT125 487 h125 r8xC125
  have h135:=j8.eug ass r8xT130 492 h130 r8xC130
  have h136:=j8.eug ass r8xT135 497 h135 r8xC135
  exact j8.ae5 h136 ass r8xEnd
open nI Finset MeasureTheory eD dD d5 jG eW in
theorem rup8xModels {ε:ℝ} {μ:Dist} {S:Finset (bY.Words 3)}
    (laws:Laws ε μ) (valid:iE μ jg)
    (live:c7 μ 3 {p | support p=S} ≠ 0) (shape:Shape ah8 S) :
    Models (mJ ah8 S) r8xL:=by
  have tags:ajm ah8 r8xL:=by
    intro l hl
    change l ∈ ([]:List Lit) at hl
    exact (List.not_mem_nil hl).elim
  apply djH laws valid live tags 0 1 rfl XJ (by decide)
  intro p ext acc clause hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  have labels:=Bool.and_eq_true_iff.mp (r8xLabels i (List.mem_range.mp hi))
  obtain ⟨l, member, hv⟩ := dDH shape ext acc _ labels.1
  exact ⟨l, of_decide_eq_true (List.all_eq_true.mp labels.2 l member), hv⟩
open nI Finset MeasureTheory eD dD d5 jG eW in
theorem row8xExcludes {ε:ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0, 1, 2} false p)
    (hm:b9 s 0 1=ah8.m) (hu:b9 (support p) 0 2=ah8.u)
    (hv:b9 (support p) 1 2=ah8.v):False:=by
  have shape:=inside b3Q entry hm hu hv
  obtain ⟨l,hl,_⟩ := l9 rup8xRefutes (rup8xModels laws valid entry.live shape)
  change l ∈ ([]:List Lit) at hl
  exact List.not_mem_nil hl
end bF.j9
end
end
end

section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
namespace dL
lemma dLn:zY ez= true:=by
  have h:ez.primary.stateChunks.toList= [a76,a77,a78,a79,a7a,a7b,a7c,a7d,a7e,a7f,a1d,a1e,a1f,a1g,a1h,a1i,a1j,a1k,a1l,a1n,a1o,a1q,a1r,a1s,a1t,a1u,a1v,a1w,a1x,a1y,a1z]:=rfl
  rw [zY,h]
  simp only [eot,List.all_cons,List.all_nil,dLL,dLM,dLN,dLO,dLP,dLQ,dLR,dLS,dLT,dLU,dya,dyb,dyc,dyd,dye,dyf,dyg,dyh,dyi,dyj,dyk,dyl,dym,dyo,dyp,dyq,dyr,dys,dyt,dyu,dyv,Bool.and_self]
end dL
end
end
open Bool renaming true_and → Z4
open List renaming not_mem_nil → Z5, mem_cons → Z6, all_append → Z7
open aY renaming paletteRows → zPR
def P8.lpword30x46w2 :Nat:=0xf60bd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c1810204081021c37b05ec18d0204481021bd7b05ebd81020408101ebd7b05ec181020408101ebd8305ebd81020448101ebd7b05ebd81020408101ebd8305ebd81020408101ebd82f5ec181020408101ebd8305ebd81020408101ec17af5ec181020408101ec183060c181020408101ec17b05ebd81020408101ec183060c1810204081021c382f5ec18d0224081021bd82f5ebd850204081021c17af5ec1850204081021c183060c1810204081021c182f5ec381020408101ec183060c181020408101ebd8305ebd81022408101ebd82f5ebd810204081021c17b05ec381020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd7b060bd81020448101ebd7b05ebd81020408101ebd7b060bd81020408101ebd8305ebd81020448101ebd7b05ebd81020408101ebd8305ebd81020408101ebd82f60bd81020408101ebd8305ebd81020408101ec17af60bd81020408101ec183060c181020408101ec17b05ebd81020408101ec183060c181020408101ebd82f60bd81022408101ebd82f5ebd810204081021c17af60c381020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd8305ebd81022408101ebd82f5ebd81020408101ec17b05ebd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd7af60c181020408901ebd7af60bd81020408101ebd7af60c181020408101ebd7b060bd81020408901ebd7af60bd81020408101ebd7b060bd81020408101ebd7af60c181020408901ebd7af60bd810204081021bd86f60c181020408101ec17af60bd8d0204089021bd7af60bd81020408101ec17af60bd81020408101ebd7af60c181020408101ebd7b060bd81020408101ebd7af60c181020408101ec17af60bd81020408101ebd7b060bd81020408101ec17af60bd81020408901ebd7af60bd81020408101ebd7b060bd81020408901ebd7af60bd81020408101ec17af60bd81020408101ebd7b060bd81020408101ec17af60bd81020408101ebd7b05ec181020408101ebd7b060bd81020408101ebd7b05ec181020448101ebd7b05ebd81020408101ebd7b060bd81020448101ebd7b05ebd81020408101ebd82f5ec181020408101ebd82f60bd81020408101ec17af5ec181020408101ec183060c181020408101ec17af60bd81020408101ec183060c18
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c31
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(1093,4784),(1093,4920),(1104,28720),(1104,12344),(1104,12586),(1108,4386)]:List (Nat × Nat))):False:=by
  simp only [Z6,Z5,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact row17Excludes laws valid entry hm hu hv
  · exact aPw.lanesY 540 18 1 bR2 bR1 b3X laws valid entry hm hu hv
  · exact aPx.jY bR4 bR3 b3Y laws valid entry hm hu hv
  · exact aPy.lanesY 464 15 1 bR6 bR5 b3Z laws valid entry hm hu hv
  · exact aPz.jY bR8 bR7 b40 laws valid entry hm hu hv
  · exact aPA.jY bRa bR9 b41 laws valid entry hm hu hv
end bF.j9
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c30
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(1028,5010),(1029,4874),(1029,5010),(1092,12466),(1092,4402),(1093,12466)]:List (Nat × Nat))):False:=by
  simp only [Z6,Z5,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact row8xExcludes laws valid entry hm hu hv
  · exact aPq.lanesY 484 14 1 bQQ bQP b3R laws valid entry hm hu hv
  · exact aPr.lanesY 526 29 1 bQS bQR b3S laws valid entry hm hu hv
  · exact aPs.lanesY 498 13 1 bQU bQT b3T laws valid entry hm hu hv
  · exact aPt.jY bQW bQV b3U laws valid entry hm hu hv
  · exact aPu.jY bQY bQX b3V laws valid entry hm hu hv
end bF.j9
end
section
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW Ek fD
namespace vO
lemma bKw {ε: ℝ} {μ:Dist} (h:Laws ε μ)
    (hs:iE μ (m8 ai4)) :
    c7 μ 2 {p | e4 p=2012}= 0:=by
  exact af5 h hs (fun hM hN hR=>bLw hM hN hR) rJ 7 (XJ)
    (d6E h) ad3 ckh
end vO
end
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c32
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(1108,4387),(1108,12586),(1108,4402),(1109,4147),(1109,4144),(1109,12344)]:List (Nat × Nat))):False:=by
  simp only [Z6,Z5,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPB.jY bRc bRb b42 laws valid entry hm hu hv
  · exact aPC.lanesY 520 23 1 bRe bRd b43 laws valid entry hm hu hv
  · exact aPD.lanesY 492 37 1 bRg bRf b44 laws valid entry hm hu hv
  · exact aPE.lanesY 492 23 1 bRi bRh b45 laws valid entry hm hu hv
  · exact aPF.jY bRk bRj b46 laws valid entry hm hu hv
  · exact aPG.jY bRm bRl b47 laws valid entry hm hu hv
end bF.j9
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c33
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(1109,4386),(1109,4387),(1109,12586),(1109,4402),(1364,28720),(1364,4147)]:List (Nat × Nat))):False:=by
  simp only [Z6,Z5,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPH.jY bRo bRn b48 laws valid entry hm hu hv
  · exact aPI.jY bRq bRp b49 laws valid entry hm hu hv
  · exact aPJ.lanesY 548 22 1 bRs bRr b4a laws valid entry hm hu hv
  · exact aPK.lanesY 518 24 1 bRu bRt b4b laws valid entry hm hu hv
  · exact aPL.jY bRw bRv b4c laws valid entry hm hu hv
  · exact row34Excludes laws valid entry hm hu hv
end bF.j9
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abh
def grid:Data:= ⟨1093,4402,[[0,4,3],[0,5,0],[0,5,1],[1,4,3],[1,5,0],[1,5,1],[2,3,4],[3,2,0],[3,2,1],[4,0,2],[4,1,2],[5,0,5],[5,1,5]],920⟩
def groups:List GZ:= [
  ⟨0,1,0,[335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406]⟩,⟨0,1,1,[407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478]⟩,⟨1,2,1,[479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550]⟩]
def choices:List Choice:= [
  ⟨335,0,1,(8850,18432)⟩,⟨336,0,1,(12674,1093)⟩,⟨337,0,1,(1093,12344)⟩,⟨338,0,1,(12344,1093)⟩,⟨339,0,1,(65,4784)⟩,⟨340,0,1,(9000,2049)⟩,⟨341,0,1,(2117,8362)⟩,⟨342,0,1,(9000,18432)⟩,⟨343,0,1,(12344,19520)⟩,⟨344,0,1,(8362,19520)⟩,⟨345,0,1,(18432,9000)⟩,⟨346,0,1,(19460,8362)⟩,⟨347,0,1,(65,9000)⟩,⟨348,0,1,(8322,19460)⟩,⟨349,0,1,(4354,1093)⟩,⟨350,0,1,(16388,4874)⟩,⟨351,0,1,(4784,1025)⟩,⟨352,0,1,(2117,8322)⟩,⟨353,0,1,(19460,4402)⟩,⟨354,0,1,(4402,19460)⟩,⟨355,0,1,(4784,17408)⟩,⟨356,0,1,(1093,4402)⟩,⟨357,0,1,(19460,8322)⟩,⟨358,0,1,(17408,4784)⟩,⟨359,0,1,(18432,8850)⟩,⟨360,0,1,(8232,19520)⟩,⟨361,0,1,(1093,4354)⟩,⟨362,0,1,(4874,1025)⟩,⟨363,0,1,(9000,65)⟩,⟨364,0,1,(19520,4144)⟩,⟨365,0,1,(19520,4402)⟩,⟨366,0,1,(4874,17408)⟩,⟨367,0,1,(12344,2117)⟩,⟨368,0,1,(9000,16448)⟩,⟨369,0,1,(19520,8232)⟩,⟨370,0,1,(19460,4354)⟩,⟨371,0,1,(4402,1093)⟩,⟨372,0,1,(12674,2117)⟩,⟨373,0,1,(16448,4784)⟩,⟨374,0,1,(8362,2117)⟩,⟨375,0,1,(4402,19520)⟩,⟨376,0,1,(1025,4874)⟩,⟨377,0,1,(16448,9000)⟩,⟨378,0,1,(5,8850)⟩,⟨379,0,1,(19520,12344)⟩,⟨380,0,1,(8232,2117)⟩,⟨381,0,1,(4144,1093)⟩,⟨382,0,1,(4874,5)⟩,⟨383,0,1,(2117,8232)⟩,⟨384,0,1,(8850,2049)⟩,⟨385,0,1,(4144,19520)⟩,⟨386,0,1,(4874,16388)⟩,⟨387,0,1,(2117,12674)⟩,⟨388,0,1,(19520,8362)⟩,⟨389,0,1,(2049,9000)⟩,⟨390,0,1,(8322,2117)⟩,⟨391,0,1,(12674,19460)⟩,⟨392,0,1,(17408,4874)⟩,⟨393,0,1,(1093,4144)⟩,⟨394,0,1,(5,4874)⟩,⟨395,0,1,(8362,19460)⟩,⟨396,0,1,(19460,12674)⟩,⟨397,0,1,(1093,12674)⟩,⟨398,0,1,(4784,65)⟩,⟨399,0,1,(4784,16448)⟩,⟨400,0,1,(2117,12344)⟩,⟨401,0,1,(16388,8850)⟩,⟨402,0,1,(2049,8850)⟩,⟨403,0,1,(4354,19460)⟩,⟨404,0,1,(8850,5)⟩,⟨405,0,1,(1025,4784)⟩,⟨406,0,1,(8850,16388)⟩,⟨407,0,1,(8227,3160)⟩,⟨408,0,1,(2252,28704)⟩,⟨409,0,1,(2120,28704)⟩,⟨410,0,1,(3,1804)⟩,⟨411,0,1,(1104,4131)⟩,⟨412,0,1,(4097,1804)⟩,⟨413,0,1,(2888,8193)⟩,⟨414,0,1,(16386,2708)⟩,⟨415,0,1,(3460,28674)⟩,⟨416,0,1,(28704,2120)⟩,⟨417,0,1,(2888,24576)⟩,⟨418,0,1,(28704,1104)⟩,⟨419,0,1,(3460,8227)⟩,⟨420,0,1,(28704,3160)⟩,⟨421,0,1,(33,1744)⟩,⟨422,0,1,(33,2888)⟩,⟨423,0,1,(8227,2180)⟩,⟨424,0,1,(1804,3)⟩,⟨425,0,1,(1284,4131)⟩,⟨426,0,1,(20480,1804)⟩,⟨427,0,1,(1804,16386)⟩,⟨428,0,1,(2708,3)⟩,⟨429,0,1,(1804,4097)⟩,⟨430,0,1,(2708,16386)⟩,⟨431,0,1,(1804,20480)⟩,⟨432,0,1,(1364,28674)⟩,⟨433,0,1,(28674,2252)⟩,⟨434,0,1,(3160,8227)⟩,⟨435,0,1,(16386,1804)⟩,⟨436,0,1,(1744,4097)⟩,⟨437,0,1,(28674,3460)⟩,⟨438,0,1,(1744,20480)⟩,⟨439,0,1,(28674,1364)⟩,⟨440,0,1,(24576,2708)⟩,⟨441,0,1,(3160,28704)⟩,⟨442,0,1,(16416,1744)⟩,⟨443,0,1,(1744,33)⟩,⟨444,0,1,(16416,2888)⟩,⟨445,0,1,(1364,28704)⟩,⟨446,0,1,(1744,16416)⟩,⟨447,0,1,(1104,28704)⟩,⟨448,0,1,(2180,28674)⟩,⟨449,0,1,(8227,2252)⟩,⟨450,0,1,(28674,1284)⟩,⟨451,0,1,(8193,2888)⟩,⟨452,0,1,(8193,2708)⟩,⟨453,0,1,(4131,3460)⟩,⟨454,0,1,(2180,8227)⟩,⟨455,0,1,(3460,4131)⟩,⟨456,0,1,(4131,1364)⟩,⟨457,0,1,(8227,3460)⟩,⟨458,0,1,(1284,28674)⟩,⟨459,0,1,(2888,33)⟩,⟨460,0,1,(2888,16416)⟩,⟨461,0,1,(4097,1744)⟩,⟨462,0,1,(3,2708)⟩,⟨463,0,1,(2708,8193)⟩,⟨464,0,1,(28704,2252)⟩,⟨465,0,1,(2708,24576)⟩,⟨466,0,1,(4131,1104)⟩,⟨467,0,1,(4131,1284)⟩,⟨468,0,1,(2252,28674)⟩,⟨469,0,1,(8227,2120)⟩,⟨470,0,1,(2120,8227)⟩,⟨471,0,1,(28704,1364)⟩,⟨472,0,1,(20480,1744)⟩,⟨473,0,1,(4131,3160)⟩,⟨474,0,1,(2252,8227)⟩,⟨475,0,1,(3160,4131)⟩,⟨476,0,1,(28674,2180)⟩,⟨477,0,1,(1364,4131)⟩,⟨478,0,1,(24576,2888)⟩,⟨479,1,2,(649,1104)⟩,⟨480,1,2,(649,17490)⟩,⟨481,1,2,(20802,129)⟩,⟨482,1,2,(20532,9)⟩,⟨483,1,2,(649,1284)⟩,⟨484,1,2,(20802,2176)⟩,⟨485,1,2,(16486,10880)⟩,⟨486,1,2,(10760,1284)⟩,⟨487,1,2,(20532,2056)⟩,⟨488,1,2,(1364,10760)⟩,⟨489,1,2,(16486,8329)⟩,⟨490,1,2,(10760,16486)⟩,⟨491,1,2,(649,17700)⟩,⟨492,1,2,(129,5232)⟩,⟨493,1,2,(8329,16420)⟩,⟨494,1,2,(10760,17700)⟩,⟨495,1,2,(17490,649)⟩,⟨496,1,2,(5382,513)⟩,⟨497,1,2,(1364,649)⟩,⟨498,1,2,(5382,2560)⟩,⟨499,1,2,(16420,8329)⟩,⟨500,1,2,(5232,129)⟩,⟨501,1,2,(10240,20532)⟩,⟨502,1,2,(16486,10760)⟩,⟨503,1,2,(2176,5232)⟩,⟨504,1,2,(10880,1364)⟩,⟨505,1,2,(1104,649)⟩,⟨506,1,2,(8193,20532)⟩,⟨507,1,2,(5232,2176)⟩,⟨508,1,2,(8329,16450)⟩,⟨509,1,2,(5382,9)⟩,⟨510,1,2,(5232,513)⟩,⟨511,1,2,(16450,10880)⟩,⟨512,1,2,(1284,10760)⟩,⟨513,1,2,(10880,16450)⟩,⟨514,1,2,(2056,5382)⟩,⟨515,1,2,(8329,17490)⟩,⟨516,1,2,(5232,2560)⟩,⟨517,1,2,(20532,8193)⟩,⟨518,1,2,(16420,10760)⟩,⟨519,1,2,(5382,2056)⟩,⟨520,1,2,(10880,1104)⟩,⟨521,1,2,(20532,10240)⟩,⟨522,1,2,(17700,8329)⟩,⟨523,1,2,(8329,16486)⟩,⟨524,1,2,(2560,5382)⟩,⟨525,1,2,(10880,17490)⟩,⟨526,1,2,(16450,8329)⟩,⟨527,1,2,(1284,649)⟩,⟨528,1,2,(2056,20532)⟩,⟨529,1,2,(513,5382)⟩,⟨530,1,2,(9,5382)⟩,⟨531,1,2,(10880,16486)⟩,⟨532,1,2,(8329,17700)⟩,⟨533,1,2,(129,20802)⟩,⟨534,1,2,(2560,5232)⟩,⟨535,1,2,(649,1364)⟩,⟨536,1,2,(17700,10760)⟩,⟨537,1,2,(2176,20802)⟩,⟨538,1,2,(20802,8193)⟩,⟨539,1,2,(17490,10880)⟩,⟨540,1,2,(10240,20802)⟩,⟨541,1,2,(513,5232)⟩,⟨542,1,2,(10760,16420)⟩,⟨543,1,2,(1364,10880)⟩,⟨544,1,2,(20802,10240)⟩,⟨545,1,2,(10760,1364)⟩,⟨546,1,2,(8193,20802)⟩,⟨547,1,2,(9,20532)⟩,⟨548,1,2,(1104,10880)⟩,⟨549,1,2,(17490,8329)⟩,⟨550,1,2,(17700,649)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abh
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c2Z
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(4,9098),(5,9098),(69,8850),(69,8888),(1025,4920),(1028,4402)]:List (Nat × Nat))):False:=by
  simp only [Z6,Z5,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPj.lanesY 456 12 1 bQC bQB b3K laws valid entry hm hu hv
  · exact aPk.lanesY 498 15 1 bQE bQD b3L laws valid entry hm hu hv
  · exact aPl.lanesY 470 14 1 bQG bQF b3M laws valid entry hm hu hv
  · exact aPm.jY bQI bQH b3N laws valid entry hm hu hv
  · exact aPn.jY bQK bQJ b3O laws valid entry hm hu hv
  · exact aPo.jY bQM bQL b3P laws valid entry hm hu hv
end bF.j9
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW F9
namespace dL
lemma dt8 {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (S:Finset (Words 2)) (hm:b9 S 0 1=122)
    (hO:a3x dE4 S):c7 μ 2 {p | support p=S}= 0:=by
  exact Cd laws ez cY3 dLn dXD
    (zD _ _ dXw) dXV 0 2
    aTX.1 aTX.2.1 aTX.2.2 S hm hO
lemma coA {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=122}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=122:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,huni⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hmask:b9 (support p) 0 1=122:=(gC p).trans hm
  obtain ⟨f,hf,hfit⟩ :=cfF
    (aoV p hm huni dwo dRu) [0] djB elL e6j
    ⟨0,List.mem_cons_self,cIW _⟩
  have hcase:=e8L hf
  rw [hcase] at hfit
  exact BL laws hmask hclass hfit (dt8 laws)
end dL
end
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW Ek fD
namespace Ek
open D6
lemma dwn {ε: ℝ} {μ:Dist} (h:Laws ε μ) :
    ∀ᵐ p ∂(c7 μ 2),e4 p=954→ ∀ q∈support p,q 0 ≠ q 1:=by
  exact aas h tJ ai6 dtQ dtT
    dtU dtR
end Ek
namespace vO
lemma coE {ε: ℝ} {μ:Dist} (h:Laws ε μ)
    (hs:iE μ (m8 ai4)) :
    c7 μ 2 {p | e4 p=954}= 0:=by
  exact af5 h hs (fun hM hN hR=>bLw hM hN hR) tJ 11 (XJ)
    (dwn h) ai6 cIU
end vO
end
end
section
open dD dM dM.Num
namespace dL

end dL
end
section

end
section

end
section

end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.Mh
def grid:Data:=aaQ
def groups:List GZ:= [
  ⟨0,1,0,[335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406]⟩,⟨1,2,1,[479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550]⟩,⟨1,2,4,[551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622]⟩]
def choices:List Choice:= [
  ⟨335,0,1,(8850,18432)⟩,⟨336,0,1,(12674,1093)⟩,⟨337,0,1,(1093,12344)⟩,⟨338,0,1,(12344,1093)⟩,⟨339,0,1,(65,4784)⟩,⟨340,0,1,(9000,2049)⟩,⟨341,0,1,(2117,8362)⟩,⟨342,0,1,(9000,18432)⟩,⟨343,0,1,(12344,19520)⟩,⟨344,0,1,(8362,19520)⟩,⟨345,0,1,(18432,9000)⟩,⟨346,0,1,(19460,8362)⟩,⟨347,0,1,(65,9000)⟩,⟨348,0,1,(8322,19460)⟩,⟨349,0,1,(4354,1093)⟩,⟨350,0,1,(16388,4874)⟩,⟨351,0,1,(4784,1025)⟩,⟨352,0,1,(2117,8322)⟩,⟨353,0,1,(19460,4402)⟩,⟨354,0,1,(4402,19460)⟩,⟨355,0,1,(4784,17408)⟩,⟨356,0,1,(1093,4402)⟩,⟨357,0,1,(19460,8322)⟩,⟨358,0,1,(17408,4784)⟩,⟨359,0,1,(18432,8850)⟩,⟨360,0,1,(8232,19520)⟩,⟨361,0,1,(1093,4354)⟩,⟨362,0,1,(4874,1025)⟩,⟨363,0,1,(9000,65)⟩,⟨364,0,1,(19520,4144)⟩,⟨365,0,1,(19520,4402)⟩,⟨366,0,1,(4874,17408)⟩,⟨367,0,1,(12344,2117)⟩,⟨368,0,1,(9000,16448)⟩,⟨369,0,1,(19520,8232)⟩,⟨370,0,1,(19460,4354)⟩,⟨371,0,1,(4402,1093)⟩,⟨372,0,1,(12674,2117)⟩,⟨373,0,1,(16448,4784)⟩,⟨374,0,1,(8362,2117)⟩,⟨375,0,1,(4402,19520)⟩,⟨376,0,1,(1025,4874)⟩,⟨377,0,1,(16448,9000)⟩,⟨378,0,1,(5,8850)⟩,⟨379,0,1,(19520,12344)⟩,⟨380,0,1,(8232,2117)⟩,⟨381,0,1,(4144,1093)⟩,⟨382,0,1,(4874,5)⟩,⟨383,0,1,(2117,8232)⟩,⟨384,0,1,(8850,2049)⟩,⟨385,0,1,(4144,19520)⟩,⟨386,0,1,(4874,16388)⟩,⟨387,0,1,(2117,12674)⟩,⟨388,0,1,(19520,8362)⟩,⟨389,0,1,(2049,9000)⟩,⟨390,0,1,(8322,2117)⟩,⟨391,0,1,(12674,19460)⟩,⟨392,0,1,(17408,4874)⟩,⟨393,0,1,(1093,4144)⟩,⟨394,0,1,(5,4874)⟩,⟨395,0,1,(8362,19460)⟩,⟨396,0,1,(19460,12674)⟩,⟨397,0,1,(1093,12674)⟩,⟨398,0,1,(4784,65)⟩,⟨399,0,1,(4784,16448)⟩,⟨400,0,1,(2117,12344)⟩,⟨401,0,1,(16388,8850)⟩,⟨402,0,1,(2049,8850)⟩,⟨403,0,1,(4354,19460)⟩,⟨404,0,1,(8850,5)⟩,⟨405,0,1,(1025,4784)⟩,⟨406,0,1,(8850,16388)⟩,⟨479,1,2,(16770,6145)⟩,⟨480,1,2,(6193,6)⟩,⟨481,1,2,(6193,16386)⟩,⟨482,1,2,(260,10344)⟩,⟨483,1,2,(16770,9217)⟩,⟨484,1,2,(774,15361)⟩,⟨485,1,2,(6217,17280)⟩,⟨486,1,2,(9257,16386)⟩,⟨487,1,2,(1104,17280)⟩,⟨488,1,2,(9217,16770)⟩,⟨489,1,2,(646,9217)⟩,⟨490,1,2,(16896,5232)⟩,⟨491,1,2,(774,2120)⟩,⟨492,1,2,(3160,646)⟩,⟨493,1,2,(9217,646)⟩,⟨494,1,2,(16770,15361)⟩,⟨495,1,2,(16512,9257)⟩,⟨496,1,2,(6217,16770)⟩,⟨497,1,2,(3160,17280)⟩,⟨498,1,2,(3160,774)⟩,⟨499,1,2,(17280,9297)⟩,⟨500,1,2,(774,3160)⟩,⟨501,1,2,(646,15361)⟩,⟨502,1,2,(774,6217)⟩,⟨503,1,2,(16640,6193)⟩,⟨504,1,2,(1104,646)⟩,⟨505,1,2,(5232,132)⟩,⟨506,1,2,(5232,16512)⟩,⟨507,1,2,(516,5232)⟩,⟨508,1,2,(16770,6217)⟩,⟨509,1,2,(6217,774)⟩,⟨510,1,2,(646,1104)⟩,⟨511,1,2,(16386,9257)⟩,⟨512,1,2,(5232,516)⟩,⟨513,1,2,(5232,16896)⟩,⟨514,1,2,(9257,132)⟩,⟨515,1,2,(16512,5232)⟩,⟨516,1,2,(15361,16770)⟩,⟨517,1,2,(9257,16512)⟩,⟨518,1,2,(646,3160)⟩,⟨519,1,2,(2120,17280)⟩,⟨520,1,2,(15361,646)⟩,⟨521,1,2,(132,9257)⟩,⟨522,1,2,(9297,17280)⟩,⟨523,1,2,(16896,10344)⟩,⟨524,1,2,(15361,774)⟩,⟨525,1,2,(260,6193)⟩,⟨526,1,2,(16640,10344)⟩,⟨527,1,2,(10344,260)⟩,⟨528,1,2,(10344,16640)⟩,⟨529,1,2,(6,9257)⟩,⟨530,1,2,(9297,16770)⟩,⟨531,1,2,(17280,2120)⟩,⟨532,1,2,(17280,1104)⟩,⟨533,1,2,(16386,6193)⟩,⟨534,1,2,(9257,6)⟩,⟨535,1,2,(516,10344)⟩,⟨536,1,2,(10344,516)⟩,⟨537,1,2,(9297,646)⟩,⟨538,1,2,(10344,16896)⟩,⟨539,1,2,(2120,774)⟩,⟨540,1,2,(6193,260)⟩,⟨541,1,2,(6145,16770)⟩,⟨542,1,2,(17280,6217)⟩,⟨543,1,2,(17280,3160)⟩,⟨544,1,2,(16770,9297)⟩,⟨545,1,2,(6193,16640)⟩,⟨546,1,2,(774,6145)⟩,⟨547,1,2,(132,5232)⟩,⟨548,1,2,(646,9297)⟩,⟨549,1,2,(6145,774)⟩,⟨550,1,2,(6,6193)⟩,⟨551,1,2,(8850,19520)⟩,⟨552,1,2,(8850,19457)⟩,⟨553,1,2,(12674,1093)⟩,⟨554,1,2,(9000,2052)⟩,⟨555,1,2,(1093,656)⟩,⟨556,1,2,(4402,5)⟩,⟨557,1,2,(4402,2052)⟩,⟨558,1,2,(4402,16385)⟩,⟨559,1,2,(776,19520)⟩,⟨560,1,2,(19520,4874)⟩,⟨561,1,2,(19457,12674)⟩,⟨562,1,2,(19520,920)⟩,⟨563,1,2,(9000,18432)⟩,⟨564,1,2,(18432,9000)⟩,⟨565,1,2,(8322,19457)⟩,⟨566,1,2,(4874,19520)⟩,⟨567,1,2,(4402,18432)⟩,⟨568,1,2,(4784,1028)⟩,⟨569,1,2,(4784,17408)⟩,⟨570,1,2,(19457,4354)⟩,⟨571,1,2,(18432,4402)⟩,⟨572,1,2,(17408,4784)⟩,⟨573,1,2,(1093,8850)⟩,⟨574,1,2,(16385,4402)⟩,⟨575,1,2,(8850,1093)⟩,⟨576,1,2,(19520,776)⟩,⟨577,1,2,(16385,8362)⟩,⟨578,1,2,(2052,9000)⟩,⟨579,1,2,(1093,8322)⟩,⟨580,1,2,(920,1093)⟩,⟨581,1,2,(776,2117)⟩,⟨582,1,2,(2117,4874)⟩,⟨583,1,2,(2117,920)⟩,⟨584,1,2,(9000,68)⟩,⟨585,1,2,(8362,1028)⟩,⟨586,1,2,(4874,2117)⟩,⟨587,1,2,(12674,2117)⟩,⟨588,1,2,(8362,17408)⟩,⟨589,1,2,(9000,16448)⟩,⟨590,1,2,(2052,4402)⟩,⟨591,1,2,(920,19520)⟩,⟨592,1,2,(16448,4784)⟩,⟨593,1,2,(8322,1093)⟩,⟨594,1,2,(656,1093)⟩,⟨595,1,2,(19457,8850)⟩,⟨596,1,2,(5,4402)⟩,⟨597,1,2,(5,8362)⟩,⟨598,1,2,(16448,9000)⟩,⟨599,1,2,(17408,8362)⟩,⟨600,1,2,(1028,4784)⟩,⟨601,1,2,(1093,920)⟩,⟨602,1,2,(4354,2117)⟩,⟨603,1,2,(19457,8322)⟩,⟨604,1,2,(2117,776)⟩,⟨605,1,2,(656,19520)⟩,⟨606,1,2,(19520,656)⟩,⟨607,1,2,(8362,5)⟩,⟨608,1,2,(2117,12674)⟩,⟨609,1,2,(920,2117)⟩,⟨610,1,2,(1028,8362)⟩,⟨611,1,2,(19457,4874)⟩,⟨612,1,2,(68,4784)⟩,⟨613,1,2,(4874,19457)⟩,⟨614,1,2,(12674,19457)⟩,⟨615,1,2,(8362,16385)⟩,⟨616,1,2,(19520,8850)⟩,⟨617,1,2,(1093,12674)⟩,⟨618,1,2,(2117,4354)⟩,⟨619,1,2,(68,9000)⟩,⟨620,1,2,(4784,68)⟩,⟨621,1,2,(4784,16448)⟩,⟨622,1,2,(4354,19457)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
end bF.Recursive.Mh
end
section

end
section
def P8.y40 :Nat:= 0x11001700f24010c6184444304c309587e1002200e020f110e40010c4101048e3cc02c5873e49224350b979020e0b68f151c2de421e764482c0aac70f12dd1c3c25e4010c320b7860b0222140c08ae58c43c84240514820d02d8144742c44124c31d86110f0c1dc5742e1e21fa1833f6ec50a28596a872007b1cfe5855cb8c697224162846c66cbd88619d3e32e3c611748e2002b3ca081036dbd09200060af71c206102146c478588020bc9f1a0611006041c0a18d400a1815b2a1023c2c80688402817e86a50c29e1d2777418470f4c7eeff063430b3ff0171461826c00b642c5689c801208f02050c4eb0e30e1efc120c305880665028e040a38d94221c75f9e506051d8520831c1c4890110963004d1c4040402c3b484601008dc320104092a0b1d85145814bae1dd4313a6a062a014392c161e020a1639fe207802390000431f0ada0100a260a16234610cb828c0681828182818d0acc3eeca950b09039022b8cb6989b7ff0512bc387fff200c05120b050c02145888d57504845c86ece01901fd24050c73bfc82808083090102001449e1c4011047bd5ef3980260e7080a00a387e80181025236fd3fc00f811e5830088947d000e86280a0c386166008e61c000c543c6022f50ec008a1a0013811d20ba01cbc08612444f0e8009e3840401278709431001598701d082830e052102521c3c311f871ffe002e2824a50df97fe09f898184113a8839e5cefafebc40c90ccb5c8e8de083270ec5e741780503061bc09ac31010b02badf9f120188460379bf400320f78b4142995e3aeafb3c06417f0c05fc3fc4d042a05121168740dec00181903ea0b064b8a0ac08847423f1eff3fe20da59eb77bc0a00ca2b016d0282147bbdc8c1c0d16d4138202716b83c02c067f0083b00cb08c701f0501e5f5943702390d0020c1a0058515e18402d431fd4ef780e010580f4a227866db8bffb07ffffe02008c7a08520803cffdb2042dff5ac1404e849f0d5003d2250840e18f855002a860c150006194e18400205855800a123001a04b028041174358011c6700111cf9ffc20306882000850643083ec080386290cac2806fc32a4310483e60c08597395cc8085124371cfe610ec2ba011dc300f0f88a0a60b101a0c15d0e7f3e1864487ebce03470e433fdb8628864b0d33921956187efb2da7fc1effa0f04105c3f84160a0e09003c520231dc9f1c100810100359e8828284f0c30c430fdc0e26ff80161c040365a62e2d0a0804150dbfc003dfe848d8096432d0480b60e0d8e3c108210c211018921bffc216050fe4443eff834d91c01868204090c97d8100890480a1a1708305052dd041b86dff01003c42478b4bfe01007c3e08074ba9ff0200bcdbfe071b1c0900280c08003c1e08001bdfc
end
end
end
end
end
section
section
open Bool renaming and_eq_true → Z4, true_and → Z5
open aY renaming paletteRows → zPR
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 24000 in
section
section
end
section
namespace wT
def esK:Array Nat:=(P8.words 84 720 (((((((P8.lpword30x46w0 <<< 7396 ||| P8.lpword30x46w1) <<< 7332 ||| P8.lpword30x46w2) <<< 6124 ||| P8.lpword30x46w3) <<< 5784 ||| P8.lpword30x46w4) <<< 4376 ||| P8.lpword30x46w5) <<< 800 ||| P8.lpword30x46w6) <<< 20208 ||| 0x1ec183060c181020408101ebd7af60c181020408101ebd7b060bd81020408101ebd7af60c181020408101ebd82f60bd81020408101ebd7b060bd81020408101ebd82f60bd81020408101ebd7af60c181020408101ebd7b060bd81020408101ebd7af60c181020408101ec17af60bd81020408101ebd7b060bd81020408101ec17af60bd81020408101ebd7af60c181020408101ebd82f60bd850204081021bd7af60c1810204081021c17af60c3810204081021bd82f60c381020408101ec17af60bd81020408101ebd7b060bd81020408101ebd82f60bd810204081021bd7b060c381020408101ec17af60bd81020408101ebd82f60bd81020408101ec17af60bd81020408101ebd7b05ec181020448101ebd7b05ebd81020408101ebd7b05ec181020408101ebd8305ebd81020448101ebd7b05ebd81020408101ebd8305ebd81020408101ebd82f5ec181020408101ebd8305ebd81020408101ec17af5ec181020408101ec183060c181020408101ec17b05ebd81020408101ec183060c181020408101ebd82f5ec181022408101ebd82f5ebd810204081021c17af61c181020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd8305ebd81022408101ebd82f5ebd81020408101ec17b05ebd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd7b05ec181020448101ebd7b05ebd81020408101ebd7b05ec181020408101ec17b05ebd81020448101ebd7b05ebd81020408101ec17b05ebd81020408101ebd82f5ec181020408101ebd8305ebd81020408101ec17af5ec181020408101ec183060c181020408101ec17b05ebd81020408101ec183060c1810204081021bd82f61c181020408101ec182f5ebd81020408101ec17af5ec181020408101ec183060c181120408101ec17af5ebd81020408101ec183060c181020408101ebd8305ebd81020408101ec182f5ebd81020408101ec17b05ebd81020408101ec183060c181120408101ec17af5ebd81020408101ec183060c181020408101ebd7b05ec181020408101ebd8305ebd810204081021bd7b061c181020408101ec17b05ebd81020408101ebd8305ebd81020408101ec17b05ebd81020408101ebd82f5ec181022408101ebd82f5ebd81020408101ec17af5ec181020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd82f5ec181020408101ec182f5ebd81020408101ec17af5ec181020408101ec183060c181120408101ec17af5ebd81020408101ec183060c181022408101ebd82f5ebd81020408101ec182f5ebd81020408101ec182f5ebd81020408101ec183060c181120408101ec17af5ebd81020408101ec183060c181020448101ebd7b05ebd81020408101ebd8305ebd8d0204481021bd7b05ebd81020408101ec17b05ebd81020408101ebd8305ebd81020408101ec17b05ebd81020408101ebd8305ebd81022408101ebd82f5ebd81020408101ec17b05ebd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd8305ebd81020408101ec182f5ebd81020408101ec17b05ebd81020408101ec183060c181120408101ec17af5ebd81020408101ec183060c18d0224081021bd82f5ebd81020408101ec182f5ebd81020408101ec182f5ebd81020408101ec183060c18d1204081021c17af5ebd850204081021c183060c18d0204089021bd7af60bd810204081021c37b060bd81020408901ebd7af60bd81020408101ebd82f60bd81020408101ebd7b060bd81020408101ebd82f60bd81020408901ebd7af60bd81020408101ebd7b060bd8d0204089021bd7af60bd81020408101ec17af60bd810204081021bd87060bd81020408101ec17af60bd8d0204089021bd7af60bd810204081021c382f60bd8d0204089021bd7af60bd850204081021c17af60bd850204081021bd82f60bd810204081021c186f60bd81020408101ebd7b060bd81020408101ebd82f60bd850204081021bd7b060bd810204081021c17b0e0bd810204081021bd830e0bd81020408101ec17af60bd810204081021c37b060bd8d0204481021bd7b05ebd81020408101ebd7b060bd81020408101ebd8305ebd81020448101ebd7b05ebd81020408101ebd8305ebd81020408101ebd82f60bd81020408101ebd8305ebd81020408101ec17af60bd81020408101ec183060c181020408101ec17b05ebd81020408101ec183060c1810204081021c382f60bd8d0224081021bd82f5ebd850204081021c17af60bd850204081021c183060c1810204081021c182f61bd81020408101ec183060c181020408101ebd8305ebd81022408101ebd82f5ebd810204081021c17b061bd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c181020408101ebd7b060bd81020448101ebd7b05ebd810204081021bd87060bd81020408101ec17b05ebd8d0204481021bd7b05ebd81020408101ec17b05ebd81020408101ebd82f60bd81020408101ebd8305ebd81020408101ec17af60bd81020408101ec183060c181020408101ec17b05ebd81020408101ec183060c1850204081021bd82f60bd810204081021c182f61bd810204081021c186f60bd81020408101ec183060c18d1204081021c17af5ebd850204081021c183060c1810204081021bd83061bd81020408101ec182f5ebd81020408101ec17b05ebd81020408101ec183060c181120408101ec17af5ebd81020408101ec183060c181020408101ebd7b060bd81020408101ebd8305ebd850204081021bd7b060bd810204081021c17b061bd810204081021bd83061bd81020408101ec17b05ebd81020408101ebd82f60bd81022408101ebd82f5ebd810204081021c17b0e0bd81020408101ec183060c181020408101ec182f5ebd81020408101ec183060c1810204081021bd830e0bd81020408101ec182f5ebd81020408101ec17af60bd81020408101ec183060c181120408101ec17af5ebd81020408101ec183060c18d0224081021bd82f5ebd81020408101ec182f5ebd81020408101ec182f5ebd81020408101ec183060c18d1204081021c17af5ebd850204081021c183060c18d0204481021bd7b05ebd810204081021c38305ebd8d0204481021bd7b05ebd850204081021c17b05ebd850204081021bd8305ebd810204081021c18705ebd810204081021c38305ebd8d0224081021bd82f5ebd850204081021c17b05ebd850204081021c183060c1810204081021c1830debd81020408101ec183060c1850204081021bd8305ebd810204081021c1830debd810204081021c18705ebd81020408101ec183060c18d1204081021c17af5ebd850204081021c183060c18d0224081021bd82f5ebd850204081021c182f5ebd850204081021c182f5ebd850204081021c183060c18d1204081021c17af5ebd850204081021c183060c1)).toArray
def dFv:Array Nat:=(P8.words 84 720 0x810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204083060c182f6142810204081020c182f61c38102040810214182f613d810204081020c182f5ebd810204081020c182f5ebd810204081020c282f5ec281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd8102040810214182f613d810204081020c182f5ebd810204083060c182f6142810204081020c184f5ec2810204081020c182f61c3810204081020c182f5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8b02040810213d7af5ebd81020408101ebd7af5ebd8102040810613d7b0a14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8102040810213d7b09ebd81020408101ebd7af5ebd8102040810213d7b0a1c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204181060c18309ec2810204081020c1830dec3810204081021418309ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c282f5ec2810204081021418309ebd810204081020c182f5ebd810204181060c18309ec2810204081020c184f5ec2810204081020c1830dec3810204081020c182f5ebd8b02040810614182f5ec2810204081060c182f5ec281020408106141830a143810204081060c182f5ec2810204081060c182f5ec2810204081060c182f5ec28b02040810213d7af5ebd810204081021427b09ec2810204181060bd7b09ec2810204081021427b09ec28102040810213d8509ec28102040810213d8509ec281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8b02040810213d7af5ebd810204081021427af6142810204083060bd7af6142810204081021427af61428102040810213d84f61428102040810213d84f61428102040810213d7af613d81020408101ebd7af5ebd8102040810213d7b0e14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f61c3810204083060c182f6142810204081020c182f5ebd810204081020c282f613d8102040810214182f5ec2810204081020c182f5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c282f613d810204081020c184f5ec2810204083060c182f6142810204081020c182f5ebd810204081020c182f61c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81160408101ec27af5ebd81020408101ebd7af5ebd81020408105ec27b0a14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ec27b09ebd81020408101ebd7af5ebd81020408101ec27b0a1c381020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c1830dec3810204181060c18309ec2810204081020c182f5ebd810204081020c28309ebd8102040810214182f5ec2810204081020c182f5ebd810204081020c182f5ebd810204081020c28309ebd810204081020c184f5ec2810204181060c18309ec2810204081020c182f5ebd810204081020c1830dec3810204081060c182f5ec2811604081060c282f5ec2810204081060c182f5ec2810204081060c2830a143810204081060c182f5ec2810204081060c182f5ec2810204081021427b09ec281160408101ec27af5ebd810204081021427b09ec281020418105ec17b09ec281020408101ec28509ec281020408101ec28509ec281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081021427af614281160408101ec27af5ebd810204081021427af614281020408305ec17af614281020408101ec284f614281020408101ec284f614281020408101ebd7af5ebd81020408101ec27af613d81020408101ebd7af5ebd81020408101ec27b0e14381020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd8102040810214182f5ec2810204081020c182f61c3810204081020c182f5ebd810204083060c182f6142810204081020c184f613d81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c282f5ec2810204081020c182f5ebd810204081020c182f5ebd810204081020c182f61c3810204081020c184f613d810204083060c182f614281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81022c08101ebd84f5ebd81020408105ebd850a14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd8509ebd81020408101ebd850a1c3810204081020c182f5ebd8102040810214182f5ec2810204081020c1830dec3810204081020c182f5ebd810204181060c18309ec2810204081020c18509ebd810204081020c282f5ec2810204081020c182f5ebd810204081020c182f5ebd810204081020c1830dec3810204081020c18509ebd810204181060c18309ec2810204081060c182f5ec2810204081060c182f5ec2810204081060c182f5ec2810204081060c182f5ec281022c081060c184f5ec2810204081060c1850a1438102040810213d8509ec281020408101ec28509ec28102040810213d8509ec281020408101ec28509ec281022c08101ebd84f5ebd81020418105ebd8309ec281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8102040810213d84f614281020408101ec284f61428102040810213d84f614281020408101ec284f614281022c08101ebd84f5ebd81020408305ebd82f614281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd84f613d81020408101ebd850e14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8102040810213d7b09ebd81020408101ebd7af5ebd8102040810213d7b0a1c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8b02040810213d7af5ebd81020408101ebd7af5ebd8102040830213d7b0a1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ec27b09ebd81020408101ebd7af5ebd81020408101ec27b0a1c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81160408101ec27af5ebd81020408101ebd7af5ebd81020408301ec27b0a1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd8509ebd81020408101ebd850a1c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81022c08101ebd84f5ebd81020408301ebd850a1c28b02040810213d7af5ebd810204081021427b09ec2810204181060bd7b09ec2810204081021427b09ec28102040810213d8509ec28102040810213d8509ec2810204081021427b09ec281160408101ec27af5ebd810204081021427b09ec281020418105ec17b09ec281020408101ec28509ec281020408101ec28509ec28102040810213d8509ec281020408101ec28509ec28102040810213d8509ec281020408101ec28509ec281022c08101ebd84f5ebd81020418105ebd8309ec281020458115ebd7b09ec281020458115ebd7b09ec281020458115ebd7b09ec281020458115ebd7b09ec281020458115ebd7b09ec281020458315ebd7b09f428102040810213d7af5ec281020408101ebd7af5ebd8102040810213d7b0e1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ec27af5ec281020408101ebd7af5ebd81020408101ec27b0e1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd84f5ec281020408101ebd850e1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7b0e1c381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8b02040810213d7af5ebd810204081021427af6142810204083060bd7af6142810204081021427af61428102040810213d84f61428102040810213d84f61428102040810213d7af5ec281020408101ebd7af5ebd8102040810213d7b0e1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd810204081021427af614281160408101ec27af5ebd810204081021427af614281020408305ec17af614281020408101ec284f614281020408101ec284f614281020408101ebd7af5ebd81020408101ec27af5ec281020408101ebd7af5ebd81020408101ec27b0e1c281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd8102040810213d84f614281020408101ec284f61428102040810213d84f614281020408101ec284f614281022c08101ebd84f5ebd81020408305ebd82f614281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd84f5ec281020408101ebd850e1c28102040810213d7af613d81020408101ebd7af5ebd8102040810213d7b0e14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ec27af613d81020408101ebd7af5ebd81020408101ec27b0e14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd84f613d81020408101ebd850e14381020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7b0e1c38b02040810213d7af5ebd81020408101ebd7af5ebd8102041810213d7b0e14281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81160408101ec27af5ebd81020408101ebd7af5ebd81020418101ec27b0e14281020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81020408101ebd7af5ebd81022c08101ebd84f5ebd81020418101ebd850e14281020408b15ebd7af614281020408b15ebd7af614281020408b15ebd7af614281020408b15ebd7af614281020408b15ebd7af614281020418b15ebd7afa142810204183020c1830a13d810204081020c1830e1bd810204081021418309ebd810204081020c182f5ebd810204081020c182f5ebd810204081020c282f613d810204081021418309ebd810204081020c182f5ebd810204183020c1830a13d810204081020c184f613d810204081020c1830e1bd810204081020c182f5ebd8b02040830214182f613d810204083020c182f613d81020408302141830a1c2810204083020c182f613d810204083020c182f613d810204083020c182f613d8b02040810213d7af5ebd810204081021427b0a13d810204183020bd7b0a13d810204081021427b0a13d8102040810213d850a13d8102040810213d850a13d810204081020c1830e1bd810204183020c1830a13d810204081020c182f5ebd810204081020c28309ebd8102040810214182f613d810204081020c182f5ebd810204081020c182f5ebd810204081020c28309ebd810204081020c184f613d810204183020c1830a13d810204081020c182f5ebd810204081020c1830e1bd810204083020c182f613d811604083020c282f613d810204083020c182f613d810204083020c2830a1c2810204083020c182f613d810204083020c182f613d810204081021427b0a13d81160408101ec27af5ebd810204081021427b0a13d81020418301ec17b0a13d81020408101ec2850a13d81020408101ec2850a13d810204081020c182f5ebd8102040810214182f613d810204081020c1830e1bd810204081020c182f5ebd810204183020c1830a13d810204081020c18509ebd810204081020c282f613d810204081020c182f5ebd810204081020c182f5ebd810204081020c1830e1bd810204081020c18509ebd810204183020c1830a13d810204083020c182f613d810204083020c182f613d810204083020c182f613d810204083020c182f613d81022c083020c184f613d810204083020c1850a1c28102040810213d850a13d81020408101ec2850a13d8102040810213d850a13d81020408101ec2850a13d81022c08101ebd84f5ebd81020418301ebd830a13d8b02040810213d7af5ebd810204081021427b0a13d810204183020bd7b0a13d810204081021427b0a13d8102040810213d850a13d8102040810213d850a13d810204081021427b0a13d81160408101ec27af5ebd810204081021427b0a13d81020418301ec17b0a13d81020408101ec2850a13d81020408101ec2850a13d8102040810213d850a13d81020408101ec2850a13d8102040810213d850a13d81020408101ec2850a13d81022c08101ebd84f5ebd81020418301ebd830a13d81020458b01ebd7b0a13d81020458b01ebd7b0a13d81020458b01ebd7b0a13d81020458b01ebd7b0a13d81020458b01ebd7b0a13d81020458b05ebd7b0a13e8b0204181021418309ebd810204181020c18309ebd81020418102141830e142810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd811604181020c28309ebd810204181020c18309ebd810204181020c2830e142810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd810204181020c18309ebd81022c181020c18509ebd810204181020c1850e14281020408102142850a14281020408102142850a14281020408102142850a14281020408102142850a14281020408102142850a142810204183060c1830a142).toArray
end wT
end
section
end
section
open bF

end
section
open Filter Finset MeasureTheory bY eD dD eW
open jG d5
namespace bF.Recursive
private def dVB:List (List Col):=
  [[0,1,2,3,4,5],[0,1,3,2,4,5],[0,2,4,1,3,5],[0,3,4,1,2,5],
   [1,2,5,0,3,4],[1,3,5,0,2,4],[2,4,5,0,1,3],[3,4,5,0,1,2]]
private def dVC:List (List Col):=
  [[0,1,2,3,4,5],[0,1,3,2,4,5],[4,5,2,3,0,1],[4,5,3,2,0,1]]
private def dSi (p:List Col) (a:Col):Col:=p[a.val]?.getD 0
private def cki (m:Nat) (J:Finset Col) (perm:List Col):Prop:=
  Renames m m (dSi perm)∧ ∀ a:Col,dSi perm a∈J↔ a∈tZ
private instance (m:Nat) (J:Finset Col) (perm:List Col):Decidable (cki m J perm):=
  inferInstanceAs (Decidable (_∧_))
private lemma dJD : ∀ (J:Finset Col) (b:Bool),nW 656 J b→
    b=false∧ ∃ p∈dVB,cki 656 J p:=by
  decide +kernel
private lemma dJE : ∀ (J:Finset Col) (b:Bool),nW 920 J b→
    b=false∧ ∃ p∈dVC,cki 920 J p:=by
  decide +kernel
private lemma dxx {m n:Nat} {J:Finset Col} {b:Bool} {f:Col→ Col}
    (root:n=656∨n=920) (rename:Renames m n f) (half:nW m J b) :
    b=false∧ ∃ e:Equiv.Perm Col,Renames m n e∧
      ∀ a c,DY tZ (e a) (e c)=DY J a c:=by
  let e₀:=qK rename
  let K:=J.map e₀.toEmbedding
  have image (a:Col):e₀ a∈K↔ a∈J:=by simp [K]
  have translated:nW n K b:=by
    refine ⟨by simpa [K] using half.1, ?_⟩
    intro i j edge
    obtain ⟨a,rfl⟩ :=e₀.surjective i
    obtain ⟨c,rfl⟩ :=e₀.surjective j
    simp only [image]
    exact half.2 a c ((rename.2.2 a c).trans edge)
  have candidate:b=false∧ ∃ p,cki n K p:=by
    rcases root with rfl | rfl
    · obtain ⟨hb,p,_,pf⟩ :=dJD K b translated
      exact ⟨hb,p,pf⟩
    · obtain ⟨hb,p,_,pf⟩ :=dJE K b translated
      exact ⟨hb,p,pf⟩
  obtain ⟨hb,perm,fix,matchHalf⟩ :=candidate
  let e₁:=qK fix
  let e:=e₀.trans e₁.symm
  have automorphism (a c:Col):adjacent n a c=adjacent n (e₁ a) (e₁ c):=fix.2.2 a c
  have matchInv (a:Col):e₁.symm a∈tZ↔ a∈K:=by
    simpa only [Equiv.apply_symm_apply] using (show e₁ (e₁.symm a)∈K ↔
      e₁.symm a∈tZ from matchHalf (e₁.symm a)).symm
  refine ⟨hb,e,⟨fun _ _ h=>e.injective h,e.surjective, ?_⟩, ?_⟩
  · intro a c
    have changeEdge:=automorphism (e₁.symm (e₀ a)) (e₁.symm (e₀ c))
    rw [e₁.apply_symm_apply,e₁.apply_symm_apply] at changeEdge
    exact (rename.2.2 a c).trans changeEdge.symm
  · intro a c
    change DY tZ (e₁.symm (e₀ a)) (e₁.symm (e₀ c))=DY J a c
    simp only [DY,matchInv,image]
lemma aAw {p:Profile 3} :
    b9 (support p) 0 1=b9 (support (project 2 p)) 0 1:=by
  have ext:iW (support p) (support (project 2 p)):=r9 p
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp only [gP,lJ ext]
private lemma c1l (e:Equiv.Perm Col) {k:Nat} (S:Finset (Words k)) (a b:Fin k) :
    Renames (b9 S a b) (b9 (S.map (l5 e k).toEmbedding) a b) e:=by
  refine ⟨fun _ _ h=>e.injective h,e.surjective, ?_⟩
  intro i j
  apply Bool.eq_iff_iff.mpr
  have hit (u v:Col):BZ (S.map (l5 e k).toEmbedding) a b (e u) (e v) ↔
      BZ S a b u v:=by
    constructor
    · rintro ⟨q,hq,hu,hv⟩
      obtain ⟨w,hw,rfl⟩ :=Finset.mem_map.mp hq
      exact ⟨w,hw,e.injective hu,e.injective hv⟩
    · rintro ⟨w,hw,rfl,rfl⟩
      exact ⟨l5 e k w,Finset.mem_map.mpr ⟨w,hw,rfl⟩,rfl,rfl⟩
  simp only [gP,hit,e.injective.ne_iff]
lemma dVd {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (valid:iE μ jg)
    {p:Profile 3} {key:Key} (root:keyOf (support p) key)
    (live:c7 μ 3 {q | support q=support p} ≠ 0)
    {m:Nat} {f:Col→ Col} (rename:Renames key.head.old m f) (normal:m=656∨m=920) :
    ∃ (μ' :Dist) (q:Profile 3),Laws ε μ' ∧iE μ' jg∧
      gT (c7 μ' 3) (support (project 2 q)) tZ false q∧
      b9 (support (project 2 q)) 0 1=m∧
      ∃ e:Equiv.Perm Col,Aligned e key
        ⟨⟨m,tZ,false⟩,b9 (support q) 0 2,b9 (support q) 1 2⟩ :=by
  classical
  obtain ⟨opposite,e,exactRename,half⟩ :=dxx normal rename root.2.2.2.1
  let S:=(support p).map (l5 e 3).toEmbedding
  let μ' :=l6 e μ
  have laws' :Laws ε μ' :=m9.yZ laws e
  have valid' :iE μ' jg:=mD.Eb valid e
  have live' :c7 μ' 3 {q | support q=S} ≠ 0:=by
    apply oT e 3 _ live
    intro q found
    change support q=support p at found
    change support (j7 e 3 q)=S
    rw [pC,found]
  obtain ⟨q,actual,uniform,tri⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae live'
    (ae_restrict_of_ae ((laws'.uniform 3).and laws'.triangle))
  change support q=S at actual
  have pairEq:b9 (support q) 0 1=m:=by
    apply yI (gJ _ _ _) (by rcases normal with rfl | rfl <;> decide)
    intro x y
    obtain ⟨a,rfl⟩ :=e.surjective x
    obtain ⟨b,rfl⟩ :=e.surjective y
    rw [actual, ← (c1l e (support p) 0 1).2.2 a b,root.1]
    exact exactRename.2.2 a b
  have status (a b:Fin 3) (w:Words 3) :
      jW tZ a b (l5 e 3 w)=jW key.head.half a b w:=half (w a) (w b)
  have crossing (w:Words 3) (hw:w∈support q):jW tZ 0 1 w=false:=by
    rw [actual] at hw
    obtain ⟨v,hv,rfl⟩ :=Finset.mem_map.mp hw
    exact (status 0 1 v).trans ((enP root v hv).trans opposite)
  have preserve (t:Bool) (test:ajq (support p) key.head.half 0 2 t) :
      ajq (support q) tZ 0 2 t:=by
    obtain ⟨w,hw,ht⟩ :=test
    exact ⟨l5 e 3 w,actual.symm ▸ Finset.mem_map.mpr ⟨w,hw,rfl⟩,(status 0 2 w).trans ht⟩
  have ext:iW (support q) (support (project 2 q)):=r9 q
  have supportEntry:gT (c7 μ' 3) (support (project 2 q)) tZ false q:=
    ⟨actual.symm ▸ live',ext,uniform,tq tri,
      fun w hw=> ⟨a8K ext w hw,crossing w hw⟩,aAw.symm,
      preserve true root.2.2.2.2.2.1,preserve false root.2.2.2.2.2.2⟩
  have leftRename:Renames (b9 (support p) 0 2) (b9 S 0 2) e:=
    c1l e (support p) 0 2
  have rightRename:Renames (b9 (support p) 1 2) (b9 S 1 2) e:=
    c1l e (support p) 1 2
  rw [root.2.1, ← actual] at leftRename
  rw [root.2.2.1, ← actual] at rightRename
  exact ⟨μ',q,laws',valid',supportEntry,aAw.symm.trans pairEq,e,exactRename,
    (Dq _ _ _).mpr half,opposite.symm,Or.inl ⟨leftRename,rightRename⟩⟩
end bF.Recursive
end
section
open Finset MeasureTheory
open bY dD eW D7
namespace tB
abbrev Gq:=Words 3
def q8 (q:Gq):Nat:=
  (q 0).val* 36+ (q 1).val* 6+ (q 2).val
lemma abR (q:Gq):q8 q< 216:=by
  have h0:=(q 0).isLt
  have h1:=(q 1).isLt
  have h2:=(q 2).isLt
  unfold q8
  omega
lemma C9 (q:Gq) (a:Fin 3) :
    gX.coord (q8 q) a.val=(q a).val:=by
  have coordinates : ∀ x y z:Col,
      let code:=x.val* 36+ y.val* 6+ z.val
      gX.coord code 0=x.val∧gX.coord code 1=y.val∧
        gX.coord code 2=z.val:=XJ
  have h:=coordinates (q 0) (q 1) (q 2)
  fin_cases a
  · exact h.1
  · exact h.2.1
  · exact h.2.2
lemma euV (x y:Col) :
    gX.edge x.val y.val=if x=y then 15 else jB x y:=by
  revert x y
  decide +kernel
lemma bwV (x:Col) :
    decide (x∈tK)=gX.tK x.val:=by
  revert x
  decide +kernel
lemma aGT (q:Gq) (a b:Fin 3) :
    gX.aVj (gX.coord (q8 q) a.val)
      (gX.coord (q8 q) b.val)=jW tK a b q:=by
  rw [C9,C9]
  simp only [gX.aVj,jW,bwV]
lemma aGW (q:Gq) (a b:Fin 3) :
    gX.k5 (q8 q) a.val b.val =
      if q a=q b then 15 else jB (q a) (q b):=by
  unfold gX.k5
  rw [C9,C9,euV]
private lemma aGA {m:Nat} {q:Gq} {a b:Fin 3}
    (h:q a=q b∨dD.adjacent m (q a) (q b)=true) :
    ((gX.k5 (q8 q) a.val b.val == 15) ||
      m.testBit (gX.k5 (q8 q) a.val b.val))=true:=by
  rw [aGW]
  by_cases he:q a=q b
  · simp [he]
  · have hb:=(Bool.and_eq_true_iff.mp (h.resolve_left he)).2
    simp [he,hb]
lemma aGX {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s tK true p)
    {u v:Nat} (hm:b9 s 0 1=632)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    {q:Gq} (hq:q∈support p) :
    gX.C8 u v (q8 q)=true:=by
  have hg:=entry.grid q hq
  rw [hm,hu,hv] at hg
  have hside:=(aGT q 0 1).trans hg.2
  have h01:=aGA (m:=632) (a:=0) (b:=1) hg.1.1
  have h02:=aGA (m:=u) (a:=0) (b:=2) hg.1.2.1
  have h12:=aGA (m:=v) (a:=1) (b:=2) hg.1.2.2
  change (gX.aVj (gX.coord (q8 q) 0) (gX.coord (q8 q) 1) &&
    ((gX.k5 (q8 q) 0 1 == 15) || (632:Nat).testBit (gX.k5 (q8 q) 0 1)) &&
    ((gX.k5 (q8 q) 0 2 == 15) || u.testBit (gX.k5 (q8 q) 0 2)) &&
    ((gX.k5 (q8 q) 1 2 == 15) || v.testBit (gX.k5 (q8 q) 1 2)))=true
  simp only [Z4]
  exact ⟨⟨⟨hside,h01⟩,h02⟩,h12⟩
lemma dSV {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s tK true p)
    {u v:Nat} (hm:b9 s 0 1=632)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    {q:Gq} (hq:q∈support p) :
    gX.C8 32767 32767 (q8 q)=true:=by
  have ha:=aGX entry hm hu hv hq
  have small : ∀ (x y:Col),gX.edge x.val y.val=15∨
      (32767:Nat).testBit (gX.edge x.val y.val)=true:=XJ
  have eval (a b:Fin 3): ((gX.k5 (q8 q) a.val b.val == 15) ||
      (32767:Nat).testBit (gX.k5 (q8 q) a.val b.val))=true:=by
    unfold gX.k5
    rw [C9,C9]
    rcases small (q a) (q b) with hh | hh <;> simp [hh]
  simp only [gX.C8,Z4] at ha ⊢
  exact ⟨⟨ha.1.1,eval 0 2⟩,eval 1 2⟩
lemma dFH {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s tK true p)
    {u v:Nat} (hm:b9 s 0 1=632)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    {q:Gq} (hq:q∈support p) :
    (uO.alive u v).testBit (q8 q)=true:=
  uO.cgk (abR q)
    (dSV entry hm hu hv hq) (aGX entry hm hu hv hq)
lemma Lz {T:Finset Gq} {a b:Fin 3} {i:Nat}
    (hi:i< 15) (hb: (b9 T a b).testBit i=true) :
    ∃ q∈T,gX.k5 (q8 q) a.val b.val=i:=by
  obtain ⟨c,d,hn,hi'⟩ :=a5W ⟨i,hi⟩
  have had:dD.adjacent (b9 T a b) c d=true:=
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hn,by simpa [hi'] using hb⟩
  obtain ⟨_,hw | hw⟩ :=(gP T a b c d).mp had
  · obtain ⟨q,hq,hc,hd⟩ :=hw
    exact ⟨q,hq,by simp [aGW,hc,hd,hn,hi']⟩
  · obtain ⟨q,hq,hd,hc⟩ :=hw
    have hs:jB d c=jB c d:=by simp [jB,min_comm,max_comm]
    exact ⟨q,hq,by simp [aGW,hc,hd,hn.symm,hs,hi']⟩
lemma bw0 {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s tK true p)
    {u v t:Nat} (hm:b9 s 0 1=632)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (ht:gX.Cn u v t=true) :
    ∃ q∈support p,gX.aaZ t (q8 q)=true:=by
  by_cases h0:t< 15
  · have hb: (b9 (support p) 0 1).testBit t=true:=by
      rw [← entry.pairMask01,hm]
      simpa [gX.Cn,h0] using ht
    obtain ⟨q,hq,he⟩ :=Lz h0 hb
    change gX.k5 (q8 q) 0 1=t at he
    exact ⟨q,hq,by simp [gX.aaZ,h0,he]⟩
  by_cases h1:t< 17
  · have h:t=15∨t=16:=by omega
    rcases h with rfl | rfl
    · obtain ⟨q,hq,he⟩ :=entry.agree
      exact ⟨q,hq,by simpa [gX.aaZ] using (aGT q 0 2).trans he⟩
    · obtain ⟨q,hq,he⟩ :=entry.disagree
      have he' :=(aGT q 0 2).trans he
      change gX.aVj (gX.coord (q8 q) 0)
        (gX.coord (q8 q) 2)=false at he'
      exact ⟨q,hq,by simp [gX.aaZ,he']⟩
  by_cases h2:t< 32
  · have hb: (b9 (support p) 0 2).testBit (t - 17)=true:=by
      rw [hu]
      simpa [gX.Cn,h0,h1,h2] using ht
    obtain ⟨q,hq,he⟩ :=Lz (by omega) hb
    change gX.k5 (q8 q) 0 2=t - 17 at he
    exact ⟨q,hq,by simp [gX.aaZ,h0,h2,show t ≠ 15 by omega,
      show t ≠ 16 by omega,he]⟩
  have hl:t< 47∧v.testBit (t - 32)=true:=by
    simpa [gX.Cn,h0,h1,h2] using ht
  have hb:=hv.symm ▸ hl.2
  obtain ⟨q,hq,he⟩ :=Lz (by omega) hb
  change gX.k5 (q8 q) 1 2=t - 32 at he
  exact ⟨q,hq,by simp [gX.aaZ,h0,h2,show t ≠ 15 by omega,
    show t ≠ 16 by omega,he]⟩
open uO
private def EY (m:Nat):Finset Col:=univ.filter fun x=>m.testBit x.val=true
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
lemma aaV {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s tK true p)
    {u v t w:Nat} (hm:b9 s 0 1=632)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (reject:witness u v t w=true):False:=by
  let c:=unpack w
  let a:Fin 3:= ⟨DX c.pair,(aaM c).1⟩
  let b:Fin 3:= ⟨wN c.pair,(aaM c).2⟩
  simp only [witness,Z4,decide_eq_true_eq,beq_iff_eq] at reject
  obtain ⟨⟨⟨⟨hvalid,hreq⟩,ht⟩,hwrong⟩,htarget⟩ :=reject
  simp only [elJ,Z4,Bool.not_eq_true',decide_eq_true_eq] at hvalid
  obtain ⟨⟨hrow,_⟩,hcard⟩ :=hvalid
  obtain ⟨q,hq,hhit⟩ :=bw0 entry hm hu hv hreq
  have haalive:=dFH entry hm hu hv hq
  have hhitt:=(dha ht (abR q)).trans hhit
  have hqrow: (cRF c).testBit (q8 q)=true:=by
    have hz:=congrArg (fun n:Nat=>n.testBit (q8 q)) htarget
    change (((alive u v &&& aVo t) &&& (full ^^^ cRF c)).testBit (q8 q))=_ at hz
    by_cases he: (cRF c).testBit (q8 q)=true
    · exact he
    · have hf:=Bool.eq_false_iff.mpr he
      simp [Nat.testBit_and,Nat.testBit_xor,dS7 (abR q),haalive,hhitt,hf] at hz
  have hcoords: (q a).val=c.i∧(q b).val=c.j:=by
    rw [ekI w (abR q)] at hqrow
    change ((gX.coord (q8 q) a.val == c.i) &&
      (gX.coord (q8 q) b.val == c.j))=true at hqrow
    simpa only [C9,Z4,beq_iff_eq] using hqrow
  have hm0: 0< (1 / 6: ℝ):=by norm_num
  have hx : ∀ r:Gq,0≤(p r: ℝ):=fun r=>(p r).2.1
  have hun:EZ (fun r:Gq=>(p r: ℝ)) (1 / 6):=by
    intro i j
    simpa only [mass,Finset.sum_filter,decide_eq_true_eq] using entry.uniform i j
  obtain ⟨σ,hσ,hlinks⟩ :=Fy hm0 hx hun
    (A:=fun r=>(alive u v).testBit (q8 r)=true)
    (fun _ hr=>dFH entry hm hu hv (mem_support.mpr hr)) a b (mem_support.mp hq)
  have hsub: (EY c.rows).image σ ⊆ EY c.cols:=by
    intro l hl
    obtain ⟨k,hk,rfl⟩ :=Finset.mem_image.mp hl
    have hkBits:=(Finset.mem_filter.mp hk).2
    have hkne:k ≠ q a:=by
      intro he
      change c.rows.testBit c.i=false at hrow
      rw [he,hcoords.1,hrow] at hkBits
      contradiction
    have hσne: (σ k).val ≠ c.j:=fun he=>
      hkne (σ.injective ((Fin.ext (he.trans hcoords.2.symm)).trans hσ.symm))
    obtain ⟨r,hr,hra,hrb⟩ :=hlinks k
    have hz:=congrArg (fun n:Nat=>n.testBit (q8 r)) hwrong
    have hbad: (aVu (unpack w)).testBit (q8 r)=false:=by
      simpa only [Nat.testBit_and,hr,Z5,Nat.zero_testBit] using hz
    rw [djd w (abR r)] at hbad
    change (c.rows.testBit (gX.coord (q8 r) a.val) &&
      !(c.cols.testBit (gX.coord (q8 r) b.val) ||
        (gX.coord (q8 r) b.val == c.j)))=false at hbad
    rw [C9,C9,hra,hrb] at hbad
    have hneq: ((σ k).val == c.j)=false:=beq_eq_false_iff_ne.mpr hσne
    have hc:c.cols.testBit (σ k).val=true:=by
      simpa [hkBits,hneq] using hbad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  have hle:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective,Qz,Qz] at hle
  exact (Nat.not_lt_of_ge hle) hcard
end tB
end
section
end
section
end
section
namespace g4
open bF
structure Digits where
  count:Nat
  width:Nat
  bits:Nat
def Digits.get (d:Digits) (i:Nat):Nat:=
  Nat.land (Nat.shiftRight d.bits (d.width*i)) (2^d.width-1)
def Digits.values (d:Digits):List Nat:=(List.range d.count).map d.get
structure Trail where
  unit:Digits
  conflict:Nat
abbrev Oracle:=Nat→Clause
def initial (b:Oracle) (n:Nat):Gh:=(List.range n).map b
def Inferred (v:Nat→Bool) (b:Oracle) (n:Nat):Prop:=
  ∀ i< n,pU v (b i)
lemma b8a {v:Nat→Bool} {b:Oracle} {n:Nat}
    (h:Sat v (initial b n)):Inferred v b n:=
  fun i hi=>h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
def eCz (cl:Clause) (set:Nat):Option Lit:=
  cl.find? (fun l=> !set.testBit (zX (opposite l)))
def ae2 (b:Oracle) (n:Nat):List Nat→Nat→Nat→Bool
  | [],set,last=>
    let mask:=xT (b last)
    decide (last< n) && (mask &&& set == mask)
  | i::rest,set,last=>
    match eCz (b i) set with
    | none=>false
    | some forced=>
      let mask:=xT (b i)
      decide (i< n) &&
        (mask &&& oZ (opposite forced) set == mask) &&
        ae2 b n rest (oZ forced set) last
lemma dMB {v:Nat→Bool} {b:Oracle} {n:Nat} (hb:Inferred v b n) :
    ∀ (st:List Nat) (set last:Nat),rO v set→
      ae2 b n st set last=true→False:=by
  intro st
  induction st with
  | nil=>
    intro set last hv hc
    simp only [ae2,Z4,decide_eq_true_eq,beq_iff_eq] at hc
    obtain ⟨l,hl,hh⟩ :=hb last hc.1
    exact BT (hv _ (Lx hc.2 (Ed hl))) hh
  | cons i is ih=>
    intro set last hv hc
    unfold ae2 at hc
    split at hc
    · contradiction
    · next forced h=>
      simp only [Z4,decide_eq_true_eq,beq_iff_eq] at hc
      have hf:holds v forced:=by
        obtain ⟨z,hz,hzv⟩ :=hb i hc.1.1
        have hbit:=Lx hc.1.2 (Ed hz)
        simp only [oZ,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
          decide_eq_true_eq] at hbit
        rcases hbit with hh | hh
        · exact False.elim (BT (hv _ hh) hzv)
        · have e:=congrArg opposite (E3 hh)
          have inv (a:Lit):opposite (opposite a)=a:=by
            rcases a with ⟨i,t⟩
            cases t <;> rfl
          rw [inv,inv] at e
          exact e.symm ▸ hzv
      exact ih _ _ (wL hf hv) hc.2
def bx5 (b:Oracle) (n:Nat) (t:Trail) (ass:List Lit):Bool:=
  ae2 b n t.unit.values (kV ass) t.conflict
lemma cgc {v:Nat→Bool} {b:Oracle} {n:Nat}
    {t:Trail} {ass:List Lit} (ha : ∀ z∈ass,holds v z)
    (hb:Inferred v b n) (hc:bx5 b n t ass=true):False:=
  dMB hb _ _ _ (qv _ ha) hc
def aBZ (b:Oracle) (ass:List Lit):Nat→List Trail→Bool
  | _,[]=>true
  | i,t::ts=>
    bx5 b i t ((b i).map opposite ++ ass) && aBZ b ass (i+1) ts
lemma e4x {v:Nat→Bool} {b:Oracle} {ass:List Lit}
    (ha : ∀ z∈ass,holds v z) :
    ∀ (ss:List Trail) (n:Nat),Inferred v b n→
      aBZ b ass n ss=true→Inferred v b (n+ss.length):=by
  intro ss
  induction ss with
  | nil=>intro n hb _; exact hb
  | cons t ts ih=>
    intro n hb hc
    simp only [aBZ,Z4] at hc
    have hn:pU v (b n):=by
      apply Classical.byContradiction
      intro nope
      refine cgc ?_ hb hc.1
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨u,hu,rfl⟩ :=List.mem_map.mp hz
        exact adW (by
          intro hu'
          have inv:opposite (opposite u)=u:=by
            rcases u with ⟨i,t⟩
            cases t <;> rfl
          rw [inv] at hu'
          exact nope ⟨u,hu,hu'⟩)
      · exact ha _ hz
    have hb' :Inferred v b (n+1):=by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
      · exact hb _ h
      · exact hn
    have eq:n+ (t::ts).length=(n+1)+ts.length:=by simp; omega
    rw [eq]
    exact ih (n+1) hb' hc.2
structure rW where
  source:Source
  rootLits:List Lit
  JL:Oracle
  baseCount:Nat
  trace:List Trail
  close:Trail
def rW.loss (r:rW):QW:=
  ⟨r.source,r.rootLits,initial r.JL r.baseCount⟩
def rW.assumptions (r:rW):List Lit:=
  r.source.extra ++ r.rootLits
def rW.check (r:rW):Bool:=
  aBZ r.JL r.assumptions r.baseCount r.trace &&
    bx5 r.JL (r.baseCount+r.trace.length) r.close r.assumptions
lemma rW.refutes {r:rW} (h:r.check=true):aBT r.loss:=by
  intro v hv ha
  obtain ⟨h1,h2⟩ :=Bool.and_eq_true_iff.mp h
  exact cgc ha (e4x ha _ _ (b8a hv) h1) h2
def rW.bvV (required:Gh) (kL:List rW)
    (close:Trail):Bool:=
  let cnf:=required ++ kL.map (fun r=>r.loss.learned)
  kL.all rW.check &&
    bx5 (fun i=>cnf[i]?.getD []) cnf.length close []
lemma rW.aV1 {w:Nat→Bool} {required:Gh}
    {kL:List rW} {close:Trail} (checked:bvV required kL close=true)
    (hreq:Sat w required) (hmod : ∀ L∈kL,Models w L.loss):False:=by
  obtain ⟨h1,h2⟩ :=Bool.and_eq_true_iff.mp checked
  apply cgc (v:=w) (by simp) ?_ h2
  intro i hi
  let cnf:=required ++ kL.map (fun r=>r.loss.learned)
  change i< cnf.length at hi
  change pU w (cnf[i]?.getD [])
  simp only [List.getElem?_eq_getElem hi,Option.getD_some]
  have hm:=List.getElem_mem (l:=cnf) hi
  change cnf[i]∈required ++ kL.map (fun L=>L.loss.learned) at hm
  rcases List.mem_append.mp hm with a | a
  · exact hreq _ a
  · obtain ⟨L,hL,hval⟩ :=List.mem_map.mp a
    rw [← hval]
    exact l9 (L.refutes (List.all_eq_true.mp h1 _ hL)) (hmod _ hL)
end g4
end
section

end
end
end

set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
open cP bY
namespace bF.j9
def r52xPagesp5:Array (Nat × Nat) := #[
  (0x5398f60d775ad5f85c30510f87f48e5396157d5d5655747c3e41cd05d19163d8b615835fd6d5ad673cc6c3ace7394df36cd934ccf334c730cc12ecb72d4af2aca928c9f2749724c9123c8d2247f1ec791cc6f1b46b1a46517c5d164531444d11c451043b0e4350bc2d0a628614be454983d43617c3b0bdcc2dc9f1ee0047cee17c5d16c5915c550291c4098e5d5715bd5d565575454d52d8f321472f99675dcb6fdb369ce9374b92b5a248c34,0x5645285145004ec4b049c4884244102081f41e01cc1a417c16812210e0aa096082046014000),
  (0x1db2a0e5364b52a59e4ac3a454d43dc9c8620f80df77addf4d45487c3811c2f850f72a12e468856a93b35101369092b94f0d1052e0f5108691444575a051f9825e5755c56f5855d5655745c6048c5852120,0x28a27624423021c2081cc1b81a418617215e14a13612210e0fa0e60d20aa09603c028014000)]
def r52xT35:List Nat:=[0xf19f9242e7e64704e32f4e626c9961252ef665275e9d1bedae06b9014c28e7ecffd4026667900f9f4e2,0x250e510bb47a7a5228270477a6db4b3b9e723aae01ae25b6f065a463c43bca71b22a0411e51,0xbd2a6539dc4bc1b3dca21768090602,0x1a10190ce033,0x10964b433]
def r52xT75:List Nat:=[0x89f1749de68f82b6184fdd5e49fb14f7b7712ca4100fd64ed90bbcb30a4a0a29882bda1a32745f17085fa093f365530b0d841ad15ab3efc55fdca5f70ca936264ea1525c6,0x100e62e4aa1d6ef232dc5300fe27cd4f2cad13c3ad2ae65490fb816c2514c415e249012528657c9e110bdd38b5fdf86b0f9c051c0147f6924c710df106f504239e4b7cc1426fd29,0xfc57abb56630eb8239120d25b1d097521fce3315b9c420ec820fc7933bc64c0e8e7fca7,0x38ac964aa1d6ef05fcb2b44f0e20c63f48911232dc5300fd64c31d5cca921f702d84a29882bc492024a50caf93c2217ba716bfb94bf79fdaaa5a4931c437c59028ddfc4dcbcdd98038a7b660a137ed156c,0x2f6cbd81311bd73256a2ac6595a31f580c1ec4280ec696fd03b6d232c840ff0ce2990173f431b54118c914d20e658604c4112b572ff5c0b6128a620ae40494a195f278442f74e2d7f72979e38c4a1206bda4931c437c41bf41a30020d4b41b110523625206ccc1426fc7f]
end bF.j9
end
end
end

section
open Bool renaming true_and → Z4
open aY renaming paletteRows → zPR

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
end
section
open bF

end
section
open cP bY
end
section
end
section

end
section
open cP bY
end
section

end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abl
def grid:Data:= ⟨1093,4402,[[0,5,0],[0,5,1],[1,4,3],[2,3,4],[3,2,0],[3,2,1],[4,1,2],[5,0,5]],656⟩
def groups:List GZ:= [
  ⟨0,1,0,[300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395]⟩,⟨1,2,1,[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]⟩,⟨1,2,2,[716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747]⟩]
def choices:List Choice:= [
  ⟨300,0,1,(9347,6156)⟩,⟨301,0,1,(8850,2052)⟩,⟨302,0,1,(6156,9347)⟩,⟨303,0,1,(1098,6193)⟩,⟨304,0,1,(2117,8362)⟩,⟨305,0,1,(8514,18596)⟩,⟨306,0,1,(9000,19457)⟩,⟨307,0,1,(4784,64)⟩,⟨308,0,1,(8520,23041)⟩,⟨309,0,1,(4144,1088)⟩,⟨310,0,1,(9226,6277)⟩,⟨311,0,1,(24770,2340)⟩,⟨312,0,1,(8362,2117)⟩,⟨313,0,1,(4784,1024)⟩,⟨314,0,1,(4784,1088)⟩,⟨315,0,1,(64,4784)⟩,⟨316,0,1,(9000,16453)⟩,⟨317,0,1,(4874,19457)⟩,⟨318,0,1,(26113,4364)⟩,⟨319,0,1,(6432,9297)⟩,⟨320,0,1,(17490,4140)⟩,⟨321,0,1,(12344,1093)⟩,⟨322,0,1,(20532,1098)⟩,⟨323,0,1,(6193,1098)⟩,⟨324,0,1,(19460,8362)⟩,⟨325,0,1,(17041,256)⟩,⟨326,0,1,(4,8850)⟩,⟨327,0,1,(1093,4402)⟩,⟨328,0,1,(16963,2344)⟩,⟨329,0,1,(8520,16933)⟩,⟨330,0,1,(16933,1290)⟩,⟨331,0,1,(12674,2117)⟩,⟨332,0,1,(1290,23041)⟩,⟨333,0,1,(2340,24770)⟩,⟨334,0,1,(9297,4140)⟩,⟨335,0,1,(16933,8520)⟩,⟨336,0,1,(18596,9226)⟩,⟨337,0,1,(19520,12344)⟩,⟨338,0,1,(17490,6432)⟩,⟨339,0,1,(9347,2340)⟩,⟨340,0,1,(4140,17490)⟩,⟨341,0,1,(8514,6277)⟩,⟨342,0,1,(9536,20532)⟩,⟨343,0,1,(12344,19520)⟩,⟨344,0,1,(6277,8514)⟩,⟨345,0,1,(16963,4364)⟩,⟨346,0,1,(1088,4784)⟩,⟨347,0,1,(23041,8520)⟩,⟨348,0,1,(8850,2048)⟩,⟨349,0,1,(20532,9536)⟩,⟨350,0,1,(1024,4784)⟩,⟨351,0,1,(6193,9536)⟩,⟨352,0,1,(19457,9000)⟩,⟨353,0,1,(4402,1093)⟩,⟨354,0,1,(9226,18596)⟩,⟨355,0,1,(4874,16453)⟩,⟨356,0,1,(8,17041)⟩,⟨357,0,1,(1290,16933)⟩,⟨358,0,1,(2344,26113)⟩,⟨359,0,1,(24770,6156)⟩,⟨360,0,1,(2344,16963)⟩,⟨361,0,1,(4364,26113)⟩,⟨362,0,1,(2117,12674)⟩,⟨363,0,1,(19457,4874)⟩,⟨364,0,1,(6156,24770)⟩,⟨365,0,1,(8362,19460)⟩,⟨366,0,1,(4364,16963)⟩,⟨367,0,1,(18596,8514)⟩,⟨368,0,1,(264,17041)⟩,⟨369,0,1,(1093,12344)⟩,⟨370,0,1,(1088,4144)⟩,⟨371,0,1,(9536,6193)⟩,⟨372,0,1,(1098,20532)⟩,⟨373,0,1,(8322,2052)⟩,⟨374,0,1,(23041,1290)⟩,⟨375,0,1,(264,16897)⟩,⟨376,0,1,(16453,9000)⟩,⟨377,0,1,(8850,4)⟩,⟨378,0,1,(9297,6432)⟩,⟨379,0,1,(4140,9297)⟩,⟨380,0,1,(2048,8850)⟩,⟨381,0,1,(4402,19520)⟩,⟨382,0,1,(2052,8850)⟩,⟨383,0,1,(17041,8)⟩,⟨384,0,1,(6432,17490)⟩,⟨385,0,1,(2052,8322)⟩,⟨386,0,1,(17041,264)⟩,⟨387,0,1,(16453,4874)⟩,⟨388,0,1,(256,17041)⟩,⟨389,0,1,(6277,9226)⟩,⟨390,0,1,(19520,4402)⟩,⟨391,0,1,(12674,19460)⟩,⟨392,0,1,(19460,12674)⟩,⟨393,0,1,(2340,9347)⟩,⟨394,0,1,(16897,264)⟩,⟨395,0,1,(26113,2344)⟩,⟨684,1,2,(649,1104)⟩,⟨685,1,2,(649,1284)⟩,⟨686,1,2,(20802,2176)⟩,⟨687,1,2,(10760,1284)⟩,⟨688,1,2,(20532,2056)⟩,⟨689,1,2,(8329,16420)⟩,⟨690,1,2,(5382,513)⟩,⟨691,1,2,(2176,5232)⟩,⟨692,1,2,(16420,8329)⟩,⟨693,1,2,(1104,649)⟩,⟨694,1,2,(8193,20532)⟩,⟨695,1,2,(5232,2176)⟩,⟨696,1,2,(8329,16450)⟩,⟨697,1,2,(5232,513)⟩,⟨698,1,2,(16450,10880)⟩,⟨699,1,2,(1284,10760)⟩,⟨700,1,2,(10880,16450)⟩,⟨701,1,2,(2056,5382)⟩,⟨702,1,2,(16420,10760)⟩,⟨703,1,2,(5382,2056)⟩,⟨704,1,2,(20532,8193)⟩,⟨705,1,2,(10880,1104)⟩,⟨706,1,2,(16450,8329)⟩,⟨707,1,2,(1284,649)⟩,⟨708,1,2,(2056,20532)⟩,⟨709,1,2,(513,5382)⟩,⟨710,1,2,(2176,20802)⟩,⟨711,1,2,(20802,8193)⟩,⟨712,1,2,(513,5232)⟩,⟨713,1,2,(10760,16420)⟩,⟨714,1,2,(8193,20802)⟩,⟨715,1,2,(1104,10880)⟩,⟨716,1,2,(776,1093)⟩,⟨717,1,2,(12674,2112)⟩,⟨718,1,2,(1093,656)⟩,⟨719,1,2,(16385,12344)⟩,⟨720,1,2,(2112,4784)⟩,⟨721,1,2,(4784,1025)⟩,⟨722,1,2,(2052,12344)⟩,⟨723,1,2,(4874,1025)⟩,⟨724,1,2,(16453,8322)⟩,⟨725,1,2,(1025,4874)⟩,⟨726,1,2,(656,1093)⟩,⟨727,1,2,(8322,19520)⟩,⟨728,1,2,(656,19520)⟩,⟨729,1,2,(8232,16453)⟩,⟨730,1,2,(19520,656)⟩,⟨731,1,2,(12344,16385)⟩,⟨732,1,2,(19460,776)⟩,⟨733,1,2,(12674,16385)⟩,⟨734,1,2,(776,19460)⟩,⟨735,1,2,(12344,2052)⟩,⟨736,1,2,(2052,4874)⟩,⟨737,1,2,(4874,2052)⟩,⟨738,1,2,(1093,776)⟩,⟨739,1,2,(19460,8232)⟩,⟨740,1,2,(8322,16453)⟩,⟨741,1,2,(19520,8322)⟩,⟨742,1,2,(4784,2112)⟩,⟨743,1,2,(16385,12674)⟩,⟨744,1,2,(8232,19460)⟩,⟨745,1,2,(16453,8232)⟩,⟨746,1,2,(1025,4784)⟩,⟨747,1,2,(2112,12674)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abl
end
section
end
end
end

set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
open cP bY
namespace bF.j9
def r52xPagesp9:Array (Nat × Nat) := #[
  (0x4b860634744523e1b11e2187c8d83d1e7f60f2d4a92749184c7386c472362187c890be1817c5b1643b0de1f0d48e8608c0b43911469174512348e0bc3b11c6b17c5323c408762187e1b8662187e1b394d93342f0a4c12ecb72d4af2aca928c9f2749724c9123c8d2247f1ec791cc6f1b4471161383dff8861f86ce5364cd304a92446d180452fe017fe0584a2187e1b394d93342f0a4c12ecb72d4af2aca928c9f2749724c9123c8d2247f1ec791cc6f1b4471144137e13334c12d4a927491214791b4d9394250f617464b8278884e4b67ac7023dfc85c48484704c90015431095c24a8f08845e,0x73a7126b86225c85b45645144e238e3162da17c0f00dc0c80b40a008c078064050028014000)]
def r52xPages:Array (Nat × Nat):=r52xPagesp0 ++ r52xPagesp1 ++ r52xPagesp2 ++ r52xPagesp3 ++ r52xPagesp4 ++ r52xPagesp5 ++ r52xPagesp6 ++ r52xPagesp7 ++ r52xPagesp8 ++ r52xPagesp9 ++ r52xPagesp10 ++ r52xPagesp11 ++ r52xPagesp12
def r52xT40:List Nat:=[0xa333d738811a8439e736975c8b9e8111602ae65490fef9ccb0e62f70de05ed3e3970766258080f949d52100770ff4e5707f,0x81f7cb1950ed48b214da50f7e13f5e4c699fbdb98914f8f268710839981496a2a27ceb01a145354492d88ad938ce36b66370bc69d832545008c6004b9817f7297a82c34e530f557068318f08b8502a8e1ae11285c6c33,0x108448d60,0x1996d2c16ac99e5af6652410e68ab9ad54937829f1e696b6153b033622b64e338dad98dc2f04d56c84b9817f7297a82c34e530987cbdbf94226024e56422e140aa386bb43658edcb599fbdba063db7b17f1959bc28db4c7f,0x50873ce6d2eb9173d0222c055cffd87317b86f02f29ab64e3026370bc69d832545008c6004b9817f7297a82c2af60ed0040e093931233e1170a0551c35ca25ac7f]
def r52xClose:Nat:=0x1c79d9df20bee420ee1cec9fc5291916cba99f10f3453912e4ece812d6520807f0644095d34e89bfae05b094531057c5afee914c3435ef2751be20de40410137fa4431
def r52xHintWords:Array (Nat × Nat × Nat):=r52xHintWordsp0 ++ r52xHintWordsp1 ++ r52xHintWordsp2 ++ r52xHintWordsp3 ++ r52xHintWordsp4
def r52xAt (i:Nat):Clause :=
  let (data, ix):=(r52xPages[i / 24]?).getD (0, 0)
  let j:=Nat.mod i 24
  let lo:=P8.low 12 (ix >>> (12*j))
  let hi:=P8.low 12 (ix >>> (12*(j+1)))
  f5 (P8.words 10 ((hi-lo)/10) (data >>> lo))
def r52xBank:j8.kD := .generated r52xAt
def r52xL:QW:=⟨(Origin.mixed 0 1:Origin aho).source, f5 [], (List.range 563).map r52xAt⟩
def r52xA:List Lit:=r52xL.source.extra ++ r52xL.rootLits
def r52xHintPage (width count tape:Nat):Array (a8T aho) :=
  (d7.jU .free [] 1 0 (P8.words width count tape):d7 aho).hints.toArray
def r52xHints:Array (Array (a8T aho)) :=
  r52xHintWords.map fun (w,n,t)=>r52xHintPage w n t
def r52xHint (i:Nat):a8T aho :=
  (((r52xHints[i / 24]?).getD #[])[Nat.mod i 24]?).getD (.base (.baseColor 0 0))
def r52xLabel (i:Nat):Bool :=
  (r52xHint i).ok && (r52xHint i).clause.all (fun l=>decide (l ∈ r52xAt i))
def r52xB (s n:Nat):Bool:=(List.range' s n).all r52xLabel
theorem r52xL0:r52xB 0 96=true:=XJ
theorem r52xL96:r52xB 96 96=true:=XJ
theorem r52xL192:r52xB 192 96=true:=XJ
theorem r52xL288:r52xB 288 96=true:=XJ
theorem r52xL384:r52xB 384 96=true:=XJ
theorem r52xL480:r52xB 480 83=true:=XJ
theorem r52xC5:j8.bvp 10 r52xBank r52xA 568 r52xT5=true:=XJ
theorem r52xC10:j8.bvp 10 r52xBank r52xA 573 r52xT10=true:=XJ
theorem r52xC15:j8.bvp 10 r52xBank r52xA 578 r52xT15=true:=XJ
theorem r52xC20:j8.bvp 10 r52xBank r52xA 583 r52xT20=true:=XJ
theorem r52xC25:j8.bvp 10 r52xBank r52xA 588 r52xT25=true:=XJ
theorem r52xC30:j8.bvp 10 r52xBank r52xA 593 r52xT30=true:=XJ
theorem r52xC35:j8.bvp 10 r52xBank r52xA 598 r52xT35=true:=XJ
theorem r52xC50:j8.bvp 10 r52xBank r52xA 613 r52xT50=true:=XJ
theorem r52xC60:j8.bvp 10 r52xBank r52xA 623 r52xT60=true:=XJ
theorem r52xC70:j8.bvp 10 r52xBank r52xA 633 r52xT70=true:=XJ
theorem r52xC75:j8.bvp 10 r52xBank r52xA 638 r52xT75=true:=XJ
theorem r52xC80:j8.bvp 10 r52xBank r52xA 643 r52xT80=true:=XJ
theorem r52xEnd:j8.EU 10 r52xBank 647 r52xClose r52xA=true:=XJ
theorem r52xLabels (i:Nat) (hi:i<563):r52xLabel i=true:=by
  have cover : ∀ i, 0≤ i→i<563→ r52xLabel i=true:=by
    refine rowRupCover r52xL0 ?_
    refine rowRupCover r52xL96 ?_
    refine rowRupCover r52xL192 ?_
    refine rowRupCover r52xL288 ?_
    refine rowRupCover r52xL384 ?_
    refine rowRupCover r52xL480 ?_
    intro i lo hi
    omega
  exact cover i (Nat.zero_le i) hi
end bF.j9
end
end
end
end
