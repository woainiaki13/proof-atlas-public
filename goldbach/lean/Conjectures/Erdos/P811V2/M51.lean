import Conjectures.Erdos.P811V2.Digits03
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import Conjectures.Erdos.P811V2.M48
import Conjectures.Erdos.P811V2.Blocks03

section
section
open List renaming not_mem_nil → Z4, mem_cons → Z5
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 50000 in
section
section
namespace aY
open cP bF f9 g4
def Ln: Data:= ⟨67,722,[[0,0,0],[0,0,2],[0,4,1],[0,5,0],[1,1,1],[1,1,3],[1,4,1],[1,5,0],[2,2,0],[2,2,2],[2,3,2],[3,2,3],[3,3,1],[3,3,3],[4,1,4],[4,4,4],[5,0,5],[5,5,5]],920⟩
private def dEG: Gh:= ko [[5]]
private def cRA: Digits:= ⟨1,5,0x1d⟩
private def WO: d7 :=
  ⟨.anchor 2 28,f5 [],⟨118,0x3eab4e09015cba0800280ebf5fff004bec09005f596cfa085018080808079ffe08003bffff0209001bfdff001fbc080807fc080800185bedfff7ffdffa04080208041a0e07cc1c0913fdff001fcdf9f20807cc3a0f140808002fdff8f7b81e0e104fd9f9f208041a0e07ac1a0810380a08801bf9ff5103ddf920280ee2080208020802080189fe42024bfee0280803ffe103fdfe50b101f95104b101fa5400b050b1f857b051ea040701ef02001801b3edff01eb53020100a0620102b101f955a01051e8020201020301030101e90200190401e90200180403edec01001804b1e8510602a065b101fef01051e902030209020b270⟩,7,DiagonalTapes.WO⟩
private lemma aEf: WO.check Ln=true:= XJ
private lemma a0w :
    j6 Ln WO.source∧ f8 Ln WO.roots=true ∧
      WO.gd Ln 0 2=true:= XJ
def aW7: jv Ln 0 2 where
  required:= dEG
  rootIds:= cRA
  pieces:= [WO]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨a0w.1,a0w.2.1,a0w.2.2,aEf⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def Az: Data:= ⟨1109,4147,[[0,0,0],[0,0,1],[0,0,5],[0,5,0],[0,5,5],[1,1,0],[1,1,1],[1,4,3],[2,2,2],[2,3,4],[3,2,0],[3,2,1],[3,3,3],[4,1,2],[4,4,4],[5,0,0],[5,0,5],[5,5,0],[5,5,5]],656⟩
private def dE9: Gh:= ko []
private def cR2: Digits:= ⟨0,1,0x0⟩
private def RA: d7 :=
  ⟨.anchor 2 31,f5 [],⟨185,0x71f8e0a00ecbbff010028087ffffe001fce9b6a090019acbdff0028081808001fde5b2a0a0029cccdfe001fc80fa8080048080808001f1fec7c0a57dbffff001838080807c80809001848080807afffff0100580a0807bffdff001808090048080803ffff07ec0a0907fffe0807c80a08003fbdedf408040800381917ebf9f3fc0902020107c82a091018080803fe0803cfedf0180e02001bdffb04280904080a0207ac280a102fd9ebf3ee0a001c080907ebffff001c080907e80bff001c19040a0907ddf9070a0c0d20aa3c09f01dcbfe101a3e0977cdee7219001c0803fee2080208020803bff82408002e0fe2090101fe0208040803ee080208010101fe03fbed530304b0f061e90401a0620401b050b101e85200a0601ab1ec501a01b1b1df4061a06302a06102a06203033bfff0bbfdc0f01050b1eb53050201b101ebf26304b201e8540306b050b101ea530405b101f855b101031e0840cfee1106b0f061e802050304b10101ef5501b051ed0301a164b1ea5302001901ec0120e20020e22430d20⟩,8,DiagonalTapes.RA⟩
private lemma aCQ: RA.check Az=true:= XJ
private lemma Yy :
    j6 Az RA.source∧ f8 Az RA.roots=true ∧
      RA.gd Az 0 5=true:= XJ
private def RD: d7 :=
  ⟨.free,f5 [4],⟨595,P8Digits.n95⟩,10,DiagonalTapes.RD⟩
private lemma aCR: RD.check Az=true:= XJ
private lemma Yz :
    j6 Az RD.source∧ f8 Az RD.roots=true ∧
      RD.gd Az 0 5=true:= XJ
def aVA: jv Az 0 5 where
  required:= dE9
  rootIds:= cR2
  pieces:= [RA,RD]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Yy.1,Yy.2.1,Yy.2.2,aCQ⟩
    · exact ⟨Yz.1,Yz.2.1,Yz.2.2,aCR⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def IQ: Data:= ⟨1802,16386,[[0,0,0],[0,0,2],[0,4,4],[0,5,4],[1,1,1],[1,4,5],[1,5,5],[2,2,0],[2,2,2],[2,3,3],[3,2,2],[3,3,3],[4,0,0],[4,0,2],[4,4,4],[5,1,1],[5,5,5]],920⟩
private def dfM: Gh:= ko [[5]]
private def cBj: Digits:= ⟨1,5,0x1d⟩
private def Qe: d7 :=
  ⟨.anchor 2 25,f5 [],⟨97,0x2808080808001f69bcba0a520807fffe08002ff80a0800180ffdff07a8080801001c0a08003bfe08002fac0808005bffff065b4dfeb178bc0a501bfe08001bd9fbf01c0bff07f80808020408040803f80803fffe07ebfc09060907fff9ff00181a0bc79c1e08501ffdff840a080018080807fc0854080803ffb3cffc702809e4080201fe0208020803edef520601fe01ed03030202010400b1ed5205a1fe61a261fc01a3edfe61fb010601ef001bb051fb01fb0104020201f80600be09f0880802afec13020801fb06020401f901ff01001901ec22e021038082030⟩,7,DiagonalTapes.Qe⟩
private lemma aBz: Qe.check IQ=true:= XJ
private lemma Wv :
    j6 IQ Qe.source∧ f8 IQ Qe.roots=true ∧
      Qe.gd IQ 0 2=true:= XJ
def aHh: jv IQ 0 2 where
  required:= dfM
  rootIds:= cBj
  pieces:= [Qe]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨Wv.1,Wv.2.1,Wv.2.2,aBz⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def Ja: Data:= ⟨1802,19458,[[0,0,0],[0,0,2],[0,4,2],[0,4,4],[0,5,2],[0,5,4],[1,1,1],[1,4,5],[1,5,5],[2,2,0],[2,2,2],[2,2,4],[2,3,3],[3,2,2],[3,3,3],[4,0,0],[4,0,2],[4,4,2],[4,4,4],[5,1,1],[5,5,5]],920⟩
private def dfR: Gh:= ko [[5]]
private def cBo: Digits:= ⟨1,5,0x1d⟩
private def Qm: d7 :=
  ⟨.anchor 2 29,f5 [],⟨85,0x48080808080028080808080039acbdff001f28181c09520807fffe0807ffffff003808080807f80809001fefffff07bc0809005bffff001fcc0a09003bcdf8f408001c0b03e80803fd03fc0800280b07cc180b10180fedfcf01bee0807bc2c0a90180a090018080807fbff54080803fc09020801ff02090208020803edea5201fe020501eb0201010302010101010201010100b051eb020208050603effa020b01ed001f03f905a061eb02050303edef01ffa1fa67001ab1ebf208001c61ec00210503040⟩,7,DiagonalTapes.Qm⟩
private lemma aBE: Qm.check Ja=true:= XJ
private lemma WC :
    j6 Ja Qm.source∧ f8 Ja Qm.roots=true ∧
      Qm.gd Ja 0 2=true:= XJ
def aHm: jv Ja 0 2 where
  required:= dfR
  rootIds:= cBo
  pieces:= [Qm]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨WC.1,WC.2.1,WC.2.2,aBE⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def H7: Data:= ⟨1364,28720,[[0,0,0],[0,0,5],[0,5,0],[0,5,3],[0,5,5],[1,1,1],[1,4,3],[1,4,5],[2,2,2],[2,3,4],[3,2,1],[3,3,3],[4,1,2],[4,4,4],[5,0,0],[5,0,5],[5,5,0],[5,5,5]],656⟩
private def dfw: Gh:= ko [[5]]
private def cB3: Digits:= ⟨1,5,0x1d⟩
private def Oa: d7 :=
  ⟨.anchor 2 26,f5 [],⟨92,0x7fffe08001fffffff0018080808001808080807b808090048080803ffff002fec080804080807e9fbf7d8280d102fddf8f41a0c07fff80807c81e0b103bdff8f40c060803d9fc00280807c81c0e140808062e8bff10cd3e0900d84808f01ffdff83ffff840808801bffff001bedff73ff31ef0501fb0501ee0101040101020101010101010061eca0190201ed070203edf90102020c01f90501ef001e01ee0102040201f8020400be09f08808007808023fed1701fc02020c01ee01021a7091ed21e02102020200a26⟩,7,DiagonalTapes.Oa⟩
private lemma aAK: Oa.check H7=true:= XJ
private lemma Rq :
    j6 H7 Oa.source∧ f8 H7 Oa.roots=true ∧
      Oa.gd H7 0 5=true:= XJ
def aH1: jv H7 0 5 where
  required:= dfw
  rootIds:= cB3
  pieces:= [Oa]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨Rq.1,Rq.2.1,Rq.2.2,aAK⟩
  outer_ok:= XJ
end aY
end
section
open MeasureTheory
open dD bY eW eD d5
open nT jE Gz Dt
open d6 (Ee mapped)
namespace tB
private lemma b9q :
    uO.representatives.all (fun r=> decide (r.1< 32768∧ r.2< 32768))=true:= by
  decide +kernel
private lemma cXE {μ: Dist} (valid: iE μ Ck)
    (e: Equiv.Perm Col): iE (l6 e μ) Ck:= by
  apply vO.aGS (h:= valid) (e:= e)
  intro m hm
  simp only [Z5,Z4,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma afb {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck) (safe : ∀ m ∈ Ck,jS m=true)
    (Bm: uO.survivors= a8g)
    {s: Finset (Words 2)} {p: Profile 3} (entry: gT (c7 μ 3) s tK true p)
    {u v: Nat} (hm: b9 s 0 1= 632)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (rep: (u,v) ∈ uO.representatives): False:= by
  rcases uO.b9r rep with hit | ⟨t,w,check⟩
  · rw [Bm] at hit
    obtain ⟨r,_,hkey⟩ := List.mem_map.mp hit
    exact bvT laws valid safe r entry hm
      (hu.trans (congrArg Prod.fst hkey).symm) (hv.trans (congrArg Prod.snd hkey).symm)
  · exact aaV entry hm hu hv check
private lemma dtn {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck) (safe : ∀ m ∈ Ck,jS m=true)
    (Bm: uO.survivors= a8g)
    {s: Finset (Words 2)} {p: Profile 3} (entry: gT (c7 μ 3) s tK true p)
    {u v: Nat} (hm: b9 s 0 1= 632)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (cover: covered u v): False:= by
  obtain ⟨⟨u₀,v₀⟩,rep,t,ht,htw,hcases⟩ := dI4 cover
  have hb:= List.all_eq_true.mp b9q _ rep
  simp only [decide_eq_true_eq] at hb
  obtain ⟨htCode,hpres,hmap⟩ := euo ht
  let e:= axn (Dh t) htCode
  have he : ∀ i,e i= Ee (Dh t) i:= NR _ _
  have half: DU e tK tK:= hpres
  have hroot: mapped 632 (Dh t)= 632:= (hmap 632).symm.trans htw.2.2.2.1
  have rm: Renames 632 632 e:= by
    simpa only [hroot] using (pZ he (show 632< 32768 by decide))
  have ru: Renames u₀ (a84 t u₀) e:= (hmap u₀).symm ▸ pZ he hb.1
  have rv: Renames v₀ (a84 t v₀) e:= (hmap v₀).symm ▸ pZ he hb.2
  have valid' := cXE valid e.symm
  rcases hcases with hc | hc
  · have h:= Prod.mk.inj hc
    obtain ⟨laws',q,entry',_,hm',hu',hv'⟩ :=
      Xm laws e.symm (cob half) false entry hm hu hv
        (Y7 rm) (h.1 ▸ Y7 ru) (h.2 ▸ Y7 rv)
        (by decide) hb.1 hb.2
    exact afb laws' valid' safe Bm entry' hm' (by simpa using hu')
      (by simpa using hv') rep
  · have h:= Prod.mk.inj hc
    obtain ⟨laws',q,entry',_,hm',hu',hv'⟩ :=
      Xm laws e.symm (cob half) true entry hm hu hv
        (Y7 rm) (h.1 ▸ Y7 rv) (h.2 ▸ Y7 ru)
        (by decide) hb.2 hb.1
    exact afb laws' valid' safe Bm entry' hm' (by simpa using hu')
      (by simpa using hv') rep
lemma alh {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck) (safe : ∀ m ∈ Ck,jS m=true)
    (Bm: uO.survivors= a8g) :
    c7 μ 2 {p | e4 p= 632}= 0:= by
  apply aBN laws (Allowed:= fun m=> m ∈ Ck) valid
  intro s hm p entry hu hv
  let u:= b9 (support p) 0 2
  let v:= b9 (support p) 1 2
  change u ∈ Ck at hu
  change v ∈ Ck at hv
  obtain ⟨t,ht,htw,hNorm⟩ := normalize (safe u hu)
  obtain ⟨htCode,hpres,hmap⟩ := euo ht
  let e:= axn (Dh t) htCode
  have he : ∀ i,e i= Ee (Dh t) i:= NR _ _
  have half: DU e tK tK:= hpres
  have hroot: mapped 632 (Dh t)= 632:= (hmap 632).symm.trans htw.2.2.2.1
  have rm: Renames 632 632 e:= by
    simpa only [hroot] using (pZ he (show 632< 32768 by decide))
  have bu: u< 32768:= gJ (support p) 0 2
  have bv: v< 32768:= gJ (support p) 1 2
  have ru:= pZ he bu
  have rv:= pZ he bv
  obtain ⟨laws',q,entry',_,hm',hu',hv'⟩ :=
    Xm laws e half false entry hm (show b9 (support p) 0 2= u from rfl)
      (show b9 (support p) 1 2= v from rfl) rm ru rv (by decide)
      (zK he u) (zK he v)
  simp only [Bool.false_eq_true,ite_false] at hu' hv'
  have hCanon: Dz.testBit (mapped u (Dh t))=true:= hmap u ▸ hNorm
  have hcap: jS (mapped v (Dh t))=true :=
    safe _ (Jv htCode bv hv)
  have hCovered:= d28 hCanon (d2F entry' hm' hu' hv' hcap)
  exact dtn laws' (cXE valid e) safe Bm entry' hm' hu' hv' hCovered
lemma c3c {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck) (safe : ∀ m ∈ Ck,jS m=true) :
    c7 μ 2 {p | e4 p= 632}= 0 :=
  alh laws valid safe bEc
lemma cIR {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck): c7 μ 2 {p | e4 p= 632}= 0 :=
  c3c laws valid dKG
end tB
end
section
namespace aY
open cP bF f9 g4
def Lk: Data:= ⟨35,1802,[[0,0,0],[0,0,2],[0,4,0],[0,4,2],[0,5,1],[1,1,1],[1,4,0],[1,4,2],[1,5,1],[2,2,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,0,4],[4,4,4],[5,1,5],[5,5,5]],920⟩
private def dEF: Gh:= ko [[5]]
private def cRz: Digits:= ⟨1,5,0x1d⟩
private def WM: d7 :=
  ⟨.anchor 2 28,f5 [],⟨84,0x4818c80808005f28387c08501fec0a0800181c080807fffdff020907cffdff00280a0903fdff00180c080807f80808001808080807bc0808004fc9f9f01ff8080802080028080807b83e0f14080807effdff003fedfcf7dc1c0b940808001bbff970380ee5ffb3fa0857ffb3c9ff77fa00180e0608e2ca08413df81403b1df51001801020e03e801040501fc03edfb04001bb1ec52080401030301e80603010301fc0401eb001a0303edf903a711ed52080405a061e904020901fa012401030103040⟩,7,DiagonalTapes.WM⟩
private lemma aEe: WM.check Lk=true:= XJ
private lemma a0v :
    j6 Lk WM.source∧ f8 Lk WM.roots=true ∧
      WM.gd Lk 0 2=true:= XJ
def aW6: jv Lk 0 2 where
  required:= dEF
  rootIds:= cRz
  pieces:= [WM]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨a0v.1,a0v.2.1,a0v.2.2,aEe⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def J4: Data:= ⟨1802,17410,[[0,0,0],[0,0,2],[0,4,2],[0,4,4],[0,5,4],[1,1,1],[1,4,5],[1,5,5],[2,2,0],[2,2,2],[2,2,4],[2,3,3],[3,2,2],[3,3,3],[4,0,0],[4,0,2],[4,4,2],[4,4,4],[5,1,1],[5,5,5]],920⟩
private def dfP: Gh:= ko [[5]]
private def cBm: Digits:= ⟨1,5,0x1d⟩
private def Qk: d7 :=
  ⟨.anchor 2 28,f5 [],⟨85,0x68086fffff001f48181c0a520807fffe0807dc0a0800382bfdff07a808080100580808001fefffff07bc0809005bffff07e8080801002fd9f9f7bc380e103bcff9f203fe03fc0a03fe03fc0807fc0a08001808180dc3edfa47bc380d9018080807fbfe510103fffe0203ffb3fbfe510103fbeb520701fe01fa0603b10101eb5202080504a061fb03ee0801f900a167020ab103ec51050501ec020502013e0af2afed120802090701b101ed5601fa001b01ed0021048082040⟩,7,DiagonalTapes.Qk⟩
private lemma aBC: Qk.check J4=true:= XJ
private lemma WA :
    j6 J4 Qk.source∧ f8 J4 Qk.roots=true ∧
      Qk.gd J4 0 2=true:= XJ
def aHk: jv J4 0 2 where
  required:= dfP
  rootIds:= cBm
  pieces:= [Qk]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨WA.1,WA.2.1,WA.2.2,aBC⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
private lemma bA4: e5 EW Jq 0 18 (by decide):= by decide
private lemma bA5: e5 EW Jq 18 18 (by decide):= by decide
private lemma bA6: e5 EW Jq 36 18 (by decide):= by decide
private lemma bA7: e5 EW Jq 54 18 (by decide):= by decide
private lemma bA8: e5 EW Jq 72 18 (by decide):= by decide
private lemma bA9: e5 EW Jq 90 18 (by decide):= by decide
private lemma bAa: e5 EW Jq 108 18 (by decide):= by decide
private lemma bAb: e5 EW Jq 126 18 (by decide):= by decide
private lemma bAc: e5 EW Jq 144 18 (by decide):= by decide
private lemma bAd: e5 EW Jq 162 18 (by decide):= by decide
lemma c3i :
    ∀ i: Fin EW.prem,(Jq i).ok=true ∧
      (Jq i).clause= EW.JL.clause i:= by
  have checked0:= bA4
  have vq:= e5.adjoin (sumBound:= by decide) checked0 bA5
  have tQ:= e5.adjoin (sumBound:= by decide) vq bA6
  have rL:= e5.adjoin (sumBound:= by decide) tQ bA7
  have zW:= e5.adjoin (sumBound:= by decide) rL bA8
  have w9:= e5.adjoin (sumBound:= by decide) zW bA9
  have a12:= e5.adjoin (sumBound:= by decide) w9 bAa
  have checked7:= e5.adjoin (sumBound:= by decide) a12 bAb
  have checked8:= e5.adjoin (sumBound:= by decide) checked7 bAc
  have checked9:= e5.adjoin (sumBound:= by decide) checked8 bAd
  exact e5.full (bound:= by decide) checked9
end aY
end
section
namespace aY
open cP bF f9 g4
def zA: Data:= ⟨1027,1802,[[0,0,0],[0,0,2],[0,4,0],[0,4,2],[0,5,1],[1,1,1],[1,4,0],[1,5,1],[2,2,0],[2,2,2],[2,2,4],[2,3,2],[3,2,3],[3,3,3],[4,0,2],[4,0,4],[4,4,2],[4,4,4],[5,1,5],[5,5,5]],920⟩
private def dfK: Gh:= ko [[5]]
private def cBh: Digits:= ⟨1,5,0x1d⟩
private def Qb: d7 :=
  ⟨.anchor 2 30,f5 [39],⟨56,0x100282c0a080018080808079ffe08002fffff002c080800180c080907ac080800184c0808001febffff020903fdff01001fdc0a08001e5bafff107f4a08011d0c08f03809ff801c080807effaa2020801ea001e0303df0208001e03980bf05dde101c03ec001c020301fb0201fe0201ea001c0201980bf25dfa11ec001c0201ea001c0501df040800201c02040⟩,6,DiagonalTapes.Qb⟩
private lemma aBw: Qb.check zA=true:= XJ
private lemma Wq :
    j6 zA Qb.source∧ f8 zA Qb.roots=true ∧
      Qb.gd zA 0 2=true:= XJ
private def Qc: d7 :=
  ⟨.mixed 294,f5 [38],⟨333,P8Digits.n96⟩,9,DiagonalTapes.Qc⟩
private lemma aBx: Qc.check zA=true:= XJ
private lemma Wr :
    j6 zA Qc.source∧ f8 zA Qc.roots=true ∧
      Qc.gd zA 0 2=true:= XJ
def aHf: jv zA 0 2 where
  required:= dfK
  rootIds:= cBh
  pieces:= [Qb,Qc]
  width:= 5
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Wq.1,Wq.2.1,Wq.2.2,aBw⟩
    · exact ⟨Wr.1,Wr.2.1,Wr.2.2,aBx⟩
  outer_ok:= XJ
end aY
end
section
namespace abX
open MeasureTheory bY eD dD d5 A9
def dropped: List Nat:= [632]
private def facets: List Facet:= [
  ⟨120,6264,1880,[0,3,1,2,4,5]⟩,⟨568,4920,1880,[0,1,3,2,4,5]⟩,⟨616,872,662,[1,0,2,3,4,5]⟩,⟨624,752,662,[1,0,2,3,5,4]⟩,⟨662,662,662,[0,1,2,3,4,5]⟩,⟨684,684,684,[0,1,2,3,4,5]⟩,⟨920,920,920,[0,1,2,3,4,5]⟩,⟨1880,1880,1880,[0,1,2,3,4,5]⟩]
private def removed: List Removed:= [
  ⟨632,632,[0,1,2,3,4,5]⟩]
private lemma complete : ∀ s ∈ [662,684,920,1880,632],Bm facets removed s=true:= by
  intro s hs
  simp only [Z5,Z4,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma aMP {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: iE μ Ck)
    (exclude : ∀ ε, ∀ m ∈ dropped, ∀ ν: Dist,Laws ε ν→ iE ν Ck →
      c7 ν 2 {p | e4 p= m}= 0) :
    iE μ jg :=
  narrow (old:= [662,684,920,1880,632]) (new:= [662,684,920,1880]) laws valid
    (by intro m hm; simp only [Z5,Z4,or_false] at hm; omega) (by intro m hm; simp only [Z5,Z4,or_false] at hm; omega)
    (by intro m hm; simp only [dropped,Z5,Z4,or_false] at hm; omega)
    (exclude ε) facets removed (XJ) (XJ) complete
end abX
end
section
namespace aY
open cP bF f9 g4
def Ie: Data:= ⟨291,913,[[0,0,0],[0,0,1],[0,2,2],[0,3,2],[0,5,0],[0,5,1],[1,1,0],[1,1,1],[1,1,5],[1,4,1],[2,0,0],[2,0,1],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,1,4],[4,4,4],[5,0,1],[5,0,5],[5,5,1],[5,5,5]],662⟩
private def dfz: Gh:= ko [[9]]
private def cB6: Digits:= ⟨1,22,0x20100c⟩
private def Od: d7 :=
  ⟨.anchor 4 42,f5 [],⟨49,0x1f297cfa08501fabfe08003c0808003fc80a0800181c080807dc08080028080807effdff003fddf8f01bde0d0018080e080208001e080408020807ebcbed0018082a0e001808080807fc2a0f93ddf8701c0fe20802080208020807f9ea561b03f9de01050705ec002903f9e801040101010101ff01ef0228a061de50b02019001b0⟩,6,DiagonalTapes.Od⟩
private lemma aAN: Od.check Ie=true:= XJ
private lemma SZ :
    j6 Ie Od.source∧ f8 Ie Od.roots=true ∧
      Od.gd Ie 5 1=true:= XJ
def aH4: jv Ie 5 1 where
  required:= dfz
  rootIds:= cB6
  pieces:= [Od]
  width:= 3
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨SZ.1,SZ.2.1,SZ.2.2,aAN⟩
  outer_ok:= XJ
end aY
end
end
end
end
open List renaming not_mem_nil → Z4, mem_cons → Z5, mem_finRange → Z6
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 50000 in
section
section
namespace aY
open cP bF f9 g4
def oL: Data:= ⟨258,914,[[0,0,0],[0,0,2],[0,2,0],[0,2,2],[0,3,2],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[2,0,0],[2,0,2],[2,2,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,1,4],[4,4,4],[5,0,5],[5,5,1],[5,5,5]],662⟩
private def dEs: Gh:= ko [[11]]
private def cRm: Digits:= ⟨1,22,0x20100c⟩
private def Tv: d7 :=
  ⟨.anchor 1 26,f5 [],⟨294,P8Digits.n110⟩,9,DiagonalTapes.Tv⟩
private lemma aDq: Tv.check oL=true:= XJ
private lemma Zz :
    j6 oL Tv.source∧ f8 oL Tv.roots=true ∧
      Tv.gd oL 5 1=true:= XJ
private def Tw: d7 :=
  ⟨.anchor 3 34,f5 [36],⟨300,P8Digits.n111⟩,9,DiagonalTapes.Tw⟩
private lemma aDr: Tw.check oL=true:= XJ
private lemma ZD :
    j6 oL Tw.source∧ f8 oL Tw.roots=true ∧
      Tw.gd oL 5 1=true:= XJ
private def Tx: d7 :=
  ⟨.anchor 5 47,f5 [17],⟨183,0x3fcfafbe080028295c5e08001fe8187dff001fffea08069b2c0901283808004cabff001f1fe81c0850380a09001ffbfdff0107fc0a0807dffdff001fd808090208001ff80808001ffdff020907effdff0209005bb9fbf2080208002e08020803f9fc07bc1e0f102fcff9f7fa0b020803fd001c0b040807ebcdee001bfe1a07b84e0c13fdff002bbdfcf7fffa07fe0e003a0803ebfd07a82e0f101b4bffb04c8df946bf7a0f20784808004dfe08005dfdffa03deb402e1c0608e1ff0101ff040901ff00fe0842ebfee409e1ff0101ff01020801ffb051ff0103dfff2608e1ff02080209020801ff03ee0901ea57030101b050b051ed02030103b151ef040501de001e03b1e95205010302b3affd24080208020ac02de8770207b051dc010401001903b101de51050401ed0103050405b1dc5102050100a10161a160a063b1f851029e0df07fff0200cfe8110019a511de540101010101077191e8a2601902b1de520107a0640301e9001ba061e90121001900808180850⟩,8,DiagonalTapes.Tx⟩
private lemma aDs: Tx.check oL=true:= XJ
private lemma ZE :
    j6 oL Tx.source∧ f8 oL Tx.roots=true ∧
      Tx.gd oL 5 1=true:= XJ
private def Tz: d7 :=
  ⟨.free,f5 [16,37],⟨483,P8Digits.n108⟩,9,DiagonalTapes.Tz⟩
private lemma aDt: Tz.check oL=true:= XJ
private lemma ZF :
    j6 oL Tz.source∧ f8 oL Tz.roots=true ∧
      Tz.gd oL 5 1=true:= XJ
private def TA: d7 :=
  ⟨.mixed 334,f5 [2,6,16],⟨549,P8Digits.n106⟩,10,DiagonalTapes.TA⟩
private lemma aDu: TA.check oL=true:= XJ
private lemma ZG :
    j6 oL TA.source∧ f8 oL TA.roots=true ∧
      TA.gd oL 5 1=true:= XJ
def aVT: jv oL 5 1 where
  required:= dEs
  rootIds:= cRm
  pieces:= [Tv,Tw,Tx,Tz,TA]
  width:= 5
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Zz.1,Zz.2.1,Zz.2.2,aDq⟩
    · exact ⟨ZD.1,ZD.2.1,ZD.2.2,aDr⟩
    · exact ⟨ZE.1,ZE.2.1,ZE.2.2,aDs⟩
    · exact ⟨ZF.1,ZF.2.1,ZF.2.2,aDt⟩
    · exact ⟨ZG.1,ZG.2.1,ZG.2.2,aDu⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def uj: Data:= ⟨262,17296,[[0,0,0],[0,2,2],[0,2,3],[0,3,2],[0,3,3],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[1,4,5],[2,0,0],[2,2,2],[2,3,2],[3,0,0],[3,2,3],[3,3,3],[4,1,4],[4,4,4],[5,0,5],[5,5,1],[5,5,5]],662⟩
private def dEz: Gh:= ko []
private def cRt: Digits:= ⟨0,1,0x0⟩
private def W9: d7 :=
  ⟨.anchor 2 29,f5 [],⟨235,0x58080808007fe87febff00882c09001e1f2c09006838080028180801689c08001f1fe81c08540808002bffff020907cc080800180ffdff07f80809020807fbfe08020800180bfdff0028080807cc0809003bffff07b80a0900180808003c080807cffdff0209069b8bfdb2014c7c0857fdff0209004ffdff07cdeff7bc3a18101808080209002febfef3eff807c82c19101bedfcf01ffe0a03dff807dbf80d004a0b101fe9fff3e9ec001a0c0208064b3a18c028880801387808565f49fe10cc08080100d8bbff702c0808001ffbff52090103fe03f80a03ff0101ff0101ffb053dffc20180be1fe0201fe010101fe010101fe0201fe02017dff425ffbe40107dd370605b1ef51020201b051b1dc510701060201b050b1de52010107030200b101de54050402b050a060b1dc52020204a062010401b15ffe411e08014ff8e40802080019ef310300a46102a1e9610707020201dd0101040103010102040201dc0101010401001901ef030601a061de020101030102010201010102007dfff1bfff00de0900d9e9120200190101b1de53010102010106b201dd5201001a04b101df5100180204b101dd5028b0f060b1dca0b0208084020280840201020⟩,8,DiagonalTapes.W9⟩
private lemma aE6: W9.check uj=true:= XJ
private lemma a0n :
    j6 uj W9.source∧ f8 uj W9.roots=true ∧
      W9.gd uj 5 1=true:= XJ
private def Wa: d7 :=
  ⟨.anchor 4 41,f5 [],⟨173,0x283fdf8808001fc97cba090028080808001808080800180808080018080808001fd81fc8080018080808001808080800280fabac08006c9c08001f28183bff5209001ffbfdff0107d80a08002fdbfe080208004c080807bffe08020807ec0808001ffdff020907effdff0058080803bbfdf2080208002e08020807d81a0b102fbffcf208002808040807fbdbff0303effe07b84c0a102fe9fbf01fda0a003a0803fbfe07d81e0c134bffb0283fff0048090589bfff624a1e0a001c4ffdc10101ff010408020803effe010101ff01040801ffb053effe0102080101ff0208040803edff01f95205b101dd53001b03b1ec530503b151de010100190401dfa01e04137ffee02fff44080208002fea30180102a3110101dc51001ba263b101de5104030101001801dd0100190101ec01001a01030201e802a063ee080401010504b1de560101010018b1dcf360a1020104020101010101e86100a1020103056101fea061df50b02101e01b250⟩,8,DiagonalTapes.Wa⟩
private lemma aE7: Wa.check uj=true:= XJ
private lemma a0o :
    j6 uj Wa.source∧ f8 uj Wa.roots=true ∧
      Wa.gd uj 5 1=true:= XJ
private def Wb: d7 :=
  ⟨.mixed 343,f5 [4,8],⟨526,P8Digits.n107⟩,10,DiagonalTapes.Wb⟩
private lemma aE8: Wb.check uj=true:= XJ
private lemma a0p :
    j6 uj Wb.source∧ f8 uj Wb.roots=true ∧
      Wb.gd uj 5 1=true:= XJ
def aW0: jv uj 5 1 where
  required:= dEz
  rootIds:= cRt
  pieces:= [W9,Wa,Wb]
  width:= 3
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨a0n.1,a0n.2.1,a0n.2.2,aE6⟩
    · exact ⟨a0o.1,a0o.2.1,a0o.2.2,aE7⟩
    · exact ⟨a0p.1,a0p.2.1,a0p.2.2,aE8⟩
  outer_ok:= XJ
end aY
end
section
namespace xg
open Filter Finset MeasureTheory dD eD bY eW
open gQ gQ.Num
open jf (qG rD uY vZ qz)
open dM (Ka)
private lemma ajf (d: kD) (hd: complete d=true)
    {S: Finset (Words 3)} (hs: sI S) (hm: b9 S 0 1= d.root) :
    ∃ l,Good d l ∧ ∀ q ∈ S,
      permits d.root (q 0) (q 1)=true∧ fits l.u l.v (q 0) (q 1) (q 2)=true:= by
  let u₀:= b9 S 0 2
  let v₀:= b9 S 1 2
  let u:= kH d.root v₀
  let v:= kH d.root u
  have hu : ∀ i: Fin 15,u₀.testBit i.val=true→ u.testBit i.val=true:= by
    intro i hi
    apply (qG d.root v₀ i).mpr
    intro j hj
    rw [rD]
    exact uY hs hm hi hj
  have hv : ∀ j: Fin 15,v₀.testBit j.val=true→ v.testBit j.val=true:= by
    intro j hj
    apply (qG d.root u j).mpr
    intro i hi
    rw [rD]
    exact (qG d.root v₀ i).mp hi j hj
  have words (q: Words 3) (hq: q ∈ S) :
      permits d.root (q 0) (q 1)=true ∧
        permits u (q 0) (q 2)=true∧ permits v (q 1) (q 2)=true :=
    ⟨hm ▸ qz hq 0 1,
      vZ hu (qz hq 0 2),vZ hv (qz hq 1 2)⟩
  have covered: lB d.root u v=true:= by
    apply List.all_eq_true.mpr
    intro e _
    let i:= (gQ.Num.edge e).1
    let j:= (gQ.Num.edge e).2
    change (!adjacent d.root i j ||
      (List.finRange 6).any (fun k=> (permits u i k && permits v j k) ||
        (permits u j k && permits v i k)))=true
    cases hij: adjacent d.root i j
    · simp
    · simp only [Bool.not_true,Bool.false_or,List.any_eq_true]
      rcases ((gP S 0 1 i j).mp (hm.symm ▸ hij)).2 with
        ⟨q,hq,h₀,h₁⟩ | ⟨q,hq,h₀,h₁⟩
      · obtain ⟨_,ha,hb⟩ := words q hq
        exact ⟨q 2,Z6 _,by simp [← h₀,← h₁,ha,hb]⟩
      · obtain ⟨_,ha,hb⟩ := words q hq
        exact ⟨q 2,Z6 _,by simp [← h₀,← h₁,ha,hb]⟩
  obtain ⟨l,hlu,hlv,hgood⟩ := resolve d hd (u:= u)
    (a80 d hd v₀) (Ka d.root v₀) covered
  refine ⟨l,hgood,fun q hq => ?_⟩
  rw [hlu,hlv]
  exact ⟨(words q hq).1,by simp [fits,u,v,(words q hq).2.1,(words q hq).2.2]⟩
private lemma parentMask (p: Profile 3) :
    b9 (support p) 0 1= b9 (support (project 2 p)) 0 1:= by
  have hx: iW (support p) (support (project 2 p)):= r9 p
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [gP,gP,lJ hx,lJ hx]
private lemma r6 (n: Nat) (f: Fin n→ Int): zO n f = ∑ x,f x :=
  List.sum_ofFn
private lemma dS3 {d: kD} (he: (tests d).size= 0)
    (f: Fin (tests d).size→ Int): zO (tests d).size f= 0:= by
  have: IsEmpty (Fin (tests d).size):= ⟨fun i=> by have hi:= i.isLt; omega⟩
  rw [r6,Finset.univ_eq_empty,Finset.sum_empty]
private noncomputable def zG (d: kD) (q: Words 3): ℝ :=
  cost d (q 0) (q 1) (q 2)
private lemma CQ (d: kD) (q: Words 2) :
    k3.projected (zG d) q =
      ((∑ k: C,cost d (q 0) (q 1) k: Int): ℝ) / 6:= by
  unfold k3.projected zG
  rw [Int.cast_sum]
  congr 1
private lemma cfA (d: kD) (budget: o9 d)
    (empty: (tests d).size= 0) (l: Lift) (good: Good d l) (p: Profile 3)
    (uniform : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (words : ∀ q ∈ support p,permits d.root (q 0) (q 1)=true ∧
      fits l.u l.v (q 0) (q 1) (q 2)=true) :
    k3.score (zG d) p≤ 0:= by
  let g: Fin 3→ C→ ℝ:= fun a i=> gauge d l a i
  have upper:= k3.Ec (zG d) p uniform g (by
    intro q hq
    rw [Fin.sum_univ_three]
    dsimp only [zG,g]
    exact_mod_cast good.2 (q 0) (q 1) (q 2) (words q hq).1 (words q hq).2)
  have nonpos: d.budget≤ 0:= by
    have hb:= budget.1
    rw [dS3 empty] at hb
    omega
  have hallZero: Ez d l.u l.v= 0:= by
    rw [Kw,dS3 empty]
  have bound: (∑ a: Fin 3, ∑ i: C,g a i)≤ 0:= by
    have hb:= good.1
    rw [hallZero,add_zero] at hb
    simp only [r6] at hb
    dsimp only [g]
    exact_mod_cast hb.trans nonpos
  exact upper.trans (div_nonpos_of_nonpos_of_nonneg bound (by norm_num))
lemma aas {ε: ℝ} {μ: (k: Nat)→ ProbabilityMeasure (Profile k)}
    (laws: Laws ε μ) (d: kD) (complete: complete d=true) (budget: o9 d)
    (nonneg : ∀ i j: C,permits d.root i j=true→ 0≤ zO 6 (cost d i j))
    (strict : ∀ i: C,a8v d i i) (empty: (tests d).size= 0) :
    ∀ᵐ z ∂(c7 μ 2),e4 z= d.root → ∀ q ∈ support z,q 0 ≠ q 1:= by
  filter_upwards [mC (c7 μ 2) support] with z hclass root q hq eq
  have hroot: b9 (support z) 0 1= d.root:= (gC z).trans root
  apply hclass
  apply k3.aoX laws (support z) (zG d)
  · intro w hw
    rw [CQ]
    apply div_nonneg _ (by norm_num)
    have h:= nonneg (w 0) (w 1) (hroot ▸ qz hw 0 1)
    rw [r6] at h
    exact_mod_cast h
  · refine ⟨q,hq,?_⟩
    rw [CQ]
    apply div_pos _ (by norm_num)
    have h:= strict (q 0)
    rw [a8v,r6] at h
    rw [← eq]
    exact_mod_cast h
  · filter_upwards [laws.uniform 3,laws.triangle] with p huni htri hp
    have hr: b9 (support p) 0 1= d.root:= by
      rw [parentMask,hp,hroot]
    obtain ⟨l,hl,hw⟩ := ajf d complete (tq htri) hr
    exact cfA d budget empty l hl p huni hw
end xg
end
section
namespace aY
open cP bF f9 g4
def qH: Data:= ⟨18540,24770,[[0,0,0],[0,1,3],[0,1,4],[0,5,3],[0,5,4],[1,0,2],[1,1,1],[1,1,3],[1,4,1],[2,2,2],[2,3,1],[2,3,5],[3,2,0],[3,3,1],[3,3,3],[4,1,4],[4,4,4],[4,4,5],[5,0,2],[5,5,4],[5,5,5]],657⟩
private def dEn: Gh:= ko []
private def cRg: Digits:= ⟨0,1,0x0⟩
private def Sj: d7 :=
  ⟨.anchor 1 23,f5 [],⟨166,0x280808080a005fffffffff00285ffa0901683c08001f1ff8bc08501fffff01040a0807cbfdff0028080907c80a0800380808002bfe0807efffff020900180ffdff0018080809003fdfbff9f018480e13ddfff20803dbee07cc4e1a17bfebf01c1c1c03edec01001801ef010018001a0b03fd03dff9020807ffee0807ac4c191038080903bff9f01bfbfa040c0a079c4819104bbffaf01bfe02080207b82c0e13fdfe84080983ffff83ffff8408080101ff801ff808520803ffb3bffa703a0de20802080208020803effd22e20803fddd51001ca260b10101df5305020202b10101dd510201001a02b10101dd53010107030101010101fb02b1010051fd00b10103da08201bdf310401f8010018001801ef001901df020106010201ef04a01c61df050207016e0af1e808004bff005bea11fd050100a1fa66010701df02050106010501df06010019a061de2030b0250100e02502030⟩,8,DiagonalTapes.Sj⟩
private lemma aDe: Sj.check qH=true:= XJ
private lemma Zl :
    j6 qH Sj.source∧ f8 qH Sj.roots=true ∧
      Sj.gd qH 4 5=true:= XJ
private def Sl: d7 :=
  ⟨.anchor 2 30,f5 [],⟨176,0x10c380800280febb808001ff8584c0806efbbfe0038bfea0a00dc7c08001fdfcc1dff001808080800480a08001f38185c095018080a08002fa80808004bfe0807b80a08002ffe08001fffff0028080801002fb80a08004bfe08079c0808040808040a08004bbffdf3fa09002e0803f9fb07bc2c0e13ffff001fbdecf018180f03fe0c00280807ebdbe8004828101bddfff3e9ec07e80c09003c1b17c80a09004fcbfaf41e0c07cca808277e0877f80851ff0101ff010208020801ff0103ee0801ff02080608039fffe04dff2201fe01020801ff0201fe02080203bbff2039de33010300180201de0201060603b151eb0102020204b151e902030206a061eb0502020db3eddf54010101010019b051e901fb01001a05010200b1de510303060400b051e8a301610504b1dc5104001b01010100a013eddf5504010101020200b1e8f1610301f9010100a1ff00601da061dd0101001e01010100b051e926e020e10104b07⟩,8,DiagonalTapes.Sl⟩
private lemma aDf: Sl.check qH=true:= XJ
private lemma Zm :
    j6 qH Sl.source∧ f8 qH Sl.roots=true ∧
      Sl.gd qH 4 5=true:= XJ
private def Sm: d7 :=
  ⟨.anchor 4 41,f5 [],⟨245,0x79fafff0028686dff0018080808003faf9ffa08001fffa80900880809001fdf885ffe0028080c1809005bfdff00ac0c09001f5c19ff001f7c0a00e88dfe002ebf6c0a005ff80800ccac08001f28084bff540809001c080800180a08001ffffe08001fc8080800180a0807fdff01001fffff001808080907ec0a0807affdff005c080907bc0808004fffff0107ebbbedf208001808040e0b0018080807c82e0f10180808002fbffcf2080208040801fb00180d040803ebfd07dbffff03dffb001c1819c3fe0847fc09ffc5ff401808060807ebddef05fd3e1a216ec809005c3c08f01c8bfe173e0a003fff73fe08010bfe92ee09c1fe010101ff0101fe0201ff01020800fdfe42f808c101fe010101fe010101fe010101fe010101fe010103ee0801fe0201fe020801b0520801fe0203eddd51030200a601610201b1de54030101020202b201dd5100a16106040101b051b1def1610106010400b151de01a01d60a06101b1ddf4016500a20310f10013bffde02de871010200a56301e9010702060100b1ebf2650101ed001c0209a061fc0102020103ede9a461010201020101010101ec02001800b050b051eaa261020501b05101dc01010604040201b051e802a01a0061b1dfa0b020e10020e121e1010121030200917⟩,8,DiagonalTapes.Sm⟩
private lemma aDg: Sm.check qH=true:= XJ
private lemma Zn :
    j6 qH Sm.source∧ f8 qH Sm.roots=true ∧
      Sm.gd qH 4 5=true:= XJ
private def Sz: d7 :=
  ⟨.mixed 340,f5 [2,4,8],⟨594,P8Digits.n105⟩,10,DiagonalTapes.Sz⟩
private lemma aDh: Sz.check qH=true:= XJ
private lemma Zo :
    j6 qH Sz.source∧ f8 qH Sz.roots=true ∧
      Sz.gd qH 4 5=true:= XJ
def aVO: jv qH 4 5 where
  required:= dEn
  rootIds:= cRg
  pieces:= [Sj,Sl,Sm,Sz]
  width:= 3
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨Zl.1,Zl.2.1,Zl.2.2,aDe⟩
    · exact ⟨Zm.1,Zm.2.1,Zm.2.2,aDf⟩
    · exact ⟨Zn.1,Zn.2.1,Zn.2.2,aDg⟩
    · exact ⟨Zo.1,Zo.2.1,Zo.2.2,aDh⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def KY: Data:= ⟨258,913,[[0,0,0],[0,2,2],[0,3,2],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[2,0,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,1,4],[4,4,4],[5,0,1],[5,0,5],[5,5,1],[5,5,5]],662⟩
private def dEr: Gh:= ko [[7]]
private def cRl: Digits:= ⟨1,22,0x20100c⟩
private def Tm: d7 :=
  ⟨.anchor 3 32,f5 [],⟨65,0x1f297cfa0857cc080800182ffdff07d80a0907fc0808001fdffe08001ff80a08001ffdff020907effdff005bc9fef2080208002c08020807d80c091209002fcffdf208001c080408003febfe09e20802080208020807efea501b01f901fc041c03cdffd029ec3102010101010104010101df0105010503ef021c03efee01fd010401010102040b61eba01ba061ec2018a56⟩,7,DiagonalTapes.Tm⟩
private lemma aDp: Tm.check KY=true:= XJ
private lemma Zy :
    j6 KY Tm.source∧ f8 KY Tm.roots=true ∧
      Tm.gd KY 5 1=true:= XJ
def aVS: jv KY 5 1 where
  required:= dEr
  rootIds:= cRl
  pieces:= [Tm]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨Zy.1,Zy.2.1,Zy.2.2,aDp⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def Lh: Data:= ⟨3,1802,[[0,0,0],[0,0,2],[0,4,0],[0,4,2],[0,5,1],[1,1,1],[1,4,0],[1,5,1],[2,2,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,0,4],[4,4,4],[5,1,5],[5,5,5]],920⟩
private def dED: Gh:= ko [[5]]
private def cRx: Digits:= ⟨1,5,0x1d⟩
private def WK: d7 :=
  ⟨.anchor 2 27,f5 [],⟨49,0x7bff005f58380a0957fffdff0209079ffe08002fffff002c080800180c080800380bcbfdf7e82e0800180808001fc8180b102feffcf018080807f808080018080807cc0e09902bf9fe72e7ff03f80907ff03cc08202bfe03fffe34b1fd520a03e901001db3c9fe202dec301eb3fef061e9001d0209b1fe53ee0ab1e851021da061ea021db1fe730⟩,6,DiagonalTapes.WK⟩
private lemma aEc: WK.check Lh=true:= XJ
private lemma a0t :
    j6 Lh WK.source∧ f8 Lh WK.roots=true ∧
      WK.gd Lh 0 2=true:= XJ
def aW4: jv Lh 0 2 where
  required:= dED
  rootIds:= cRx
  pieces:= [WK]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [Z5,Z4,or_false] at hr
    rcases hr with rfl
    · exact ⟨a0t.1,a0t.2.1,a0t.2.2,aEc⟩
  outer_ok:= XJ
end aY
end
end
end
end

section
open List renaming not_mem_nil → Z4, mem_cons → Z5
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 50000 in
section
section
namespace f9
open Finset MeasureTheory bY eW eD dD d5
open m9 mD
lemma c4L {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (valid:iE μ jg) {s:Finset (Words 2)} {m:Nat}
    (hm:b9 s 0 1=m) (hr:m∈reps)
    (live:c7 μ 2 {p | support p=s∧oR p< 1/6} ≠ 0)
    {d:Col} (diagonal : ![d,d]∈s) :
    ∃ a∈aBW, ∃ e:Equiv.Perm Col, ∃ t:Finset (Words 2), ∃ p:Profile 3,
      a.root=m∧b9 t 0 1=a.root∧
      Entry (c7 (l6 e μ) 3) t a.diag a.third (· ∈jg) p:=by
  obtain ⟨a,ha,f,hroot,hf,hd,_⟩ :=aQ6 hr d
  let e:=qK hf
  let t:=s.map (l5 e 2).toEmbedding
  have relabelled:c7 (l6 e μ) 2
      {q | support q=t∧oR q< 1/6} ≠ 0:=by
    change ((c7 μ 2).map (j7 e 2)) _ ≠ 0
    apply oT e 2 (c7 μ 2) live
    intro q hq
    have sameTrace:oR (j7 e 2 q)=oR q:=by
      simpa only [oR] using ayo e q
    exact ⟨(pC e 2 q).trans
      (congrArg (fun u=>u.map (l5 e 2).toEmbedding) hq.1),sameTrace.symm ▸ hq.2⟩
  obtain ⟨q,hq,_⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae live
    (ae_restrict_of_ae (laws.uniform 2))
  change support q=s∧oR q< 1/6 at hq
  have sourceMask:e4 q=m:=by
    rw [← gC q,hq.1,hm]
  have aAx:Renames (e4 q) m f:=sourceMask.symm ▸ hf
  have relabelledSupport:support (j7 e 2 q)=t:=
    (pC e 2 q).trans
      (congrArg (fun u=>u.map (l5 e 2).toEmbedding) hq.1)
  have maskBound:m< 2^15:=by
    simp only [reps,Z5,Z4,or_false] at hr
    omega
  have targetMask:b9 t 0 1=a.root:=by
    rw [hroot, ← relabelledSupport,gC,
      Ac e q aAx maskBound]
  have targetDiagonal : ![a.diag,a.diag]∈t:=by
    refine Finset.mem_map.mpr ⟨![d,d],diagonal, ?_⟩
    funext i
    have h:i=(0:Fin 2)∨i=1:=(by decide : ∀ j:Fin 2,j=0∨j=1) i
    have ed:e d=a.diag:=hd
    rcases h with rfl | rfl <;> exact ed
  obtain ⟨p,entry⟩ :=bGT (yZ laws e) (Eb valid e)
    relabelled a.diag a.third targetDiagonal
  exact ⟨a,ha,e,t,p,hroot,targetMask,entry⟩
end f9
end
section
namespace aY
private lemma bAv:e5 Jy Nl 0 18 (by decide):=by decide
private lemma bAw:e5 Jy Nl 18 18 (by decide):=by decide
private lemma bAx:e5 Jy Nl 36 18 (by decide):=by decide
private lemma bAy:e5 Jy Nl 54 18 (by decide):=by decide
private lemma bAz:e5 Jy Nl 72 18 (by decide):=by decide
private lemma bAA:e5 Jy Nl 90 18 (by decide):=by decide
private lemma bAB:e5 Jy Nl 108 18 (by decide):=by decide
private lemma bAC:e5 Jy Nl 126 17 (by decide):=by decide
lemma c3l :
    ∀ i:Fin Jy.prem,(Nl i).ok=true∧
      (Nl i).clause=Jy.JL.clause i:=by
  have checked0:=bAv
  have vq:=e5.adjoin (sumBound:=by decide) checked0 bAw
  have tQ:=e5.adjoin (sumBound:=by decide) vq bAx
  have rL:=e5.adjoin (sumBound:=by decide) tQ bAy
  have zW:=e5.adjoin (sumBound:=by decide) rL bAz
  have w9:=e5.adjoin (sumBound:=by decide) zW bAA
  have a12:=e5.adjoin (sumBound:=by decide) w9 bAB
  have checked7:=e5.adjoin (sumBound:=by decide) a12 bAC
  exact e5.full (bound:=by decide) checked7
end aY
end
end
end
end

section
open Bool renaming and_eq_true → Z4, and_true → Z5
open List renaming flatten_cons → Z6, not_mem_nil → Z7, flatten_nil → Z8, all_append → Z9, all_nil → ZA, mem_cons → ZB

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace aY
open cP bF f9 g4
def Ih: Data:= ⟨16642,17296,[[0,0,0],[0,2,2],[0,3,2],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[1,4,5],[2,0,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,1,4],[4,1,5],[4,4,4],[4,4,5],[5,0,5],[5,5,1],[5,5,4],[5,5,5]],662⟩
private def dfA: Gh:= ko [[7]]
private def cB7: Digits:= ⟨1,22,0x20100c⟩
private def Oe: d7 :=
  ⟨.anchor 3 35,f5 [],⟨275,P8Digits.n135⟩,9,DiagonalTapes.Oe⟩
private lemma aAO: Oe.check Ih=true:= XJ
private lemma T8 :
    j6 Ih Oe.source∧ f8 Ih Oe.roots=true ∧
      Oe.gd Ih 5 1=true:= XJ
def aH5: jv Ih 5 1 where
  required:= dfA
  rootIds:= cB7
  pieces:= [Oe]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨T8.1,T8.2.1,T8.2.2,aAO⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def sK: Data:= ⟨16646,17296,[[0,0,0],[0,2,2],[0,2,3],[0,3,2],[0,3,3],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[1,4,5],[2,0,0],[2,2,2],[2,3,2],[3,0,0],[3,2,3],[3,3,3],[4,1,4],[4,1,5],[4,4,4],[4,4,5],[5,0,5],[5,5,1],[5,5,4],[5,5,5]],662⟩
private def dfB: Gh:= ko []
private def cB8: Digits:= ⟨0,1,0x0⟩
private def Oi: d7 :=
  ⟨.anchor 6 56,f5 [],⟨214,0x3fffffffff002808080808001ff8884808077fbfff003f9fca0a004c3808001f2968c808540808002c0a0807cc0808002ffdff001fd80a0900283bfe0807a80a0800180808003bfdff020907b8080800180808003c080807affe08006bffff079c08090208006fafe9f2068b9c1ac148ba08520907fbfdff020900182bdbeef01d1bec1920c80808003dc808023c08019849ff702bffff8101ff87fdff07fc08520802080208020803edff010103fe010101fe010101fe010101fe010103ee080208060803efda5105001fb1dc5102001a06b1db501903020105b1db5601001db1d9f02964b1d95102001b0200f80df609008808006fff0103ff0101a9ff0059dd11010301010101010101040101010101d9010101030100190201e80705a16101e900190201a1fa6602a061e8070203a06203edeca060a262050105b1dc5501010101010101020201010100b051d901010101010101001801e901010101010101030401010101e9020201020206a064b1da7030b021e020e10020e021e021e02400180⟩,8,DiagonalTapes.Oi⟩
private lemma aAP: Oi.check sK=true:= XJ
private lemma T9 :
    j6 sK Oi.source∧ f8 sK Oi.roots=true ∧
      Oi.gd sK 5 1=true:= XJ
private def Oj: d7 :=
  ⟨.anchor 1 27,f5 [12],⟨326,P8Digits.n130⟩,9,DiagonalTapes.Oj⟩
private lemma aAQ: Oj.check sK=true:= XJ
private lemma Tj :
    j6 sK Oj.source∧ f8 sK Oj.roots=true ∧
      Oj.gd sK 5 1=true:= XJ
private def Ol: d7 :=
  ⟨.free,f5 [2,12],⟨665,P8Digits.n126⟩,10,DiagonalTapes.Ol⟩
private lemma aAR: Ol.check sK=true:= XJ
private lemma Tk :
    j6 sK Ol.source∧ f8 sK Ol.roots=true ∧
      Ol.gd sK 5 1=true:= XJ
def aH6: jv sK 5 1 where
  required:= dfB
  rootIds:= cB8
  pieces:= [Oi,Oj,Ol]
  width:= 3
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨T9.1,T9.2.1,T9.2.2,aAP⟩
    · exact ⟨Tj.1,Tj.2.1,Tj.2.2,aAQ⟩
    · exact ⟨Tk.1,Tk.2.1,Tk.2.2,aAR⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def J6: Data:= ⟨1802,17411,[[0,0,0],[0,0,2],[0,4,2],[0,4,4],[0,5,4],[1,1,1],[1,4,5],[1,5,5],[2,2,0],[2,2,2],[2,2,4],[2,3,3],[3,2,2],[3,3,3],[4,0,0],[4,0,2],[4,1,0],[4,4,2],[4,4,4],[5,0,1],[5,1,1],[5,5,5]],920⟩
private def dfQ: Gh:= ko [[5]]
private def cBn: Digits:= ⟨1,5,0x1d⟩
private def Ql: d7 :=
  ⟨.anchor 2 30,f5 [],⟨262,0x2838f8aa08008c3808003fbe8b4dfe07ffe80a0019acd9fe001e9f580a007bc80800ecdbff001f28181c09520807dc0808002bfe0807abffff001c0809001c0a080028080807abfdff001858080900180fffff07a8080801001c0a08003bfe0807abffff00280a09002c080807d80808002ffdff001c0808070f8dffb0987a09504fe9fbf41e0b13b9fef64f9c08c0b83bff00c8880a5018080803fdff01067b2dffb178dc08503bcff9f203fe0203ee0b05fd00280803dffe00280a07dfc9fc04280c0608020807ec1c0b101bd9fcf02808077b7a0a201e0808023e0900185dff720983fdff001bffff840a09001ff80851ff0101ff0101ff0101fe010101ff03ba08403bfec203ff01020801fe0201fe03ee080101020801fe0101ff010101fe010101fe010103eddc5106020101040101b15101df0605010301dd0301020303020102010100b050b1db55030201020205b1db501a0102010101a210f060b051db0101001a02010100a061b0880841fe08016fe8110019020300b051dd050201020103030401de040019010102b051dd02030706b1ec51050202a060b1df5402010201a061a061b0507e08f29dff020800cfea1101020506b051dc0106a062010101ec010018010203a062b101ec57010201b051df010201a06306b0f060b1df7480602100e0240202020⟩,9,DiagonalTapes.Ql⟩
private lemma aBD: Ql.check J6=true:= XJ
private lemma WB :
    j6 J6 Ql.source∧ f8 J6 Ql.roots=true ∧
      Ql.gd J6 0 2=true:= XJ
def aHl: jv J6 0 2 where
  required:= dfQ
  rootIds:= cBn
  pieces:= [Ql]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨WB.1,WB.2.1,WB.2.2,aBD⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
open cP bF f9 g4
def I8: Data:= ⟨6448,9552,[[0,0,0],[0,0,5],[0,5,0],[0,5,5],[1,1,1],[1,1,5],[1,4,2],[2,2,2],[2,3,1],[2,3,5],[3,2,4],[3,3,3],[4,1,3],[4,4,4],[5,0,0],[5,0,5],[5,5,0],[5,5,1],[5,5,5]],656⟩
private def dfy: Gh:= ko [[5]]
private def cB5: Digits:= ⟨1,5,0x1d⟩
private def Oc: d7 :=
  ⟨.anchor 2 27,f5 [],⟨261,P8Digits.n137⟩,9,DiagonalTapes.Oc⟩
private lemma aAM: Oc.check I8=true:= XJ
private lemma Ru :
    j6 I8 Oc.source∧ f8 I8 Oc.roots=true ∧
      Oc.gd I8 0 5=true:= XJ
def aH3: jv I8 0 5 where
  required:= dfy
  rootIds:= cB5
  pieces:= [Oc]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨Ru.1,Ru.2.1,Ru.2.2,aAM⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
def apa: List Nat:= [[4401,4402,4404],[4408,4432,4434],[4440,4496,4498],[4500,4624,4625],[4626,4632,4656],[4657,4664,4688],[4720,4752,4753],[4754,4784,4816],[4880,4882,4888],[4912,4920,5008],[5010,5136,5137],[5138,5140,5168]].flatten
lemma c3T: apa.all DH=true:= by
  simp only [apa,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
open cP bF f9 g4
def KG: Data:= ⟨1105,4401,[[0,0,0],[0,0,1],[0,0,5],[0,5,0],[0,5,1],[0,5,5],[1,1,0],[1,1,1],[1,4,3],[2,2,2],[2,3,4],[3,2,1],[3,3,3],[4,1,2],[4,4,4],[5,0,0],[5,0,5],[5,5,0],[5,5,5]],656⟩
private def dE8: Gh:= ko [[7]]
private def cR1: Digits:= ⟨1,6,0x2d⟩
private def Rz: d7 :=
  ⟨.anchor 3 34,f5 [],⟨264,P8Digits.n134⟩,9,DiagonalTapes.Rz⟩
private lemma aCP: Rz.check KG=true:= XJ
private lemma Yx :
    j6 KG Rz.source∧ f8 KG Rz.roots=true ∧
      Rz.gd KG 0 5=true:= XJ
def aVz: jv KG 0 5 where
  required:= dE8
  rootIds:= cR1
  pieces:= [Rz]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨Yx.1,Yx.2.1,Yx.2.2,aCP⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
def apb: List Nat:= [[5169,5172,5200],[5201,5202,5232],[5264,5296,5328],[5392,5394,5396],[5424,5428,5456],[5458,5648,5680],[5712,5776,6160],[6161,6162,6163],[6164,6168,6192],[6193,6194,6196],[6200,6224,6225],[6232,6256,6264]].flatten
lemma c3U: apb.all DH=true:= by
  simp only [apb,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
def aie: List Nat:= [[6288,6289,6292],[6320,6324,6416],[6417,6418,6448],[6672,6673,6680],[6800,6801,7184],[7185,7188,7248],[7249,8208,8209],[8210,8212,8213],[8214,8216,8220],[8240,8241,8242],[8244,8248,8252],[8272,8273,8274]].flatten
lemma bAQ: aie.all DH=true:= by
  simp only [aie,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
open dD dM dM.Num
namespace dL
private lemma cOd (a b: List Nat): dW (a ++ b)= dW a ||| dW b:= by
  induction a with
  | nil=> simp [dW]
  | cons x xs ih=> simp [dW,ih,Nat.or_assoc]
lemma d6Y: dW a6N= (0x41004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000100000000000000004000000040000000410000400040000000000000000000010001000000000000400040004000400041004140000000000000000000000001000000000000000040000000400000004100004000400000000000000000000100010000000000004000400040004000410041 <<< 1):= XJ
lemma d6Z: dW a6O= (0x100010001000100010401040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000040000000000000001000000010000000104000100010000000000000000000004000400000000000100010001000100010401050000000000000000000000000400000000000000010000000100000001040001000100000000000000000000040004000000000001000100010001 <<< 2087):= XJ
lemma d70: dW a6P= (0x4000400000000000000000000100010000000000004000400040004000410041400000000000000000000000010000000000000000400000004000000041000040004000000000000000000001000100000000000040004000400040004100410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000100000000000000004000000040000000410000400040000000000000000000010001 <<< 5769):= XJ
lemma d71: dW a6Q= (0x40000000400000004100004000400000000000000000000100010000000000004000400040004000410041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000040000000400000004100004000400000000000000000000100010000000000004000400040004000410041400000000000000000000000010000000000000000400000004000000041 <<< 8465):= XJ
lemma d72: dW a6R= (P8Digits.n128 <<< 10649):= XJ
lemma d73: dW a6S= (0x40004000410041400000000000000000000000010000000000000000400000004000000041000040004000000000000000000001000100000000000040004000400040004100414000000000000000000000000100000000000000004000000040000000410000400040000000000000000000010001000000000000400040004000400041 <<< 15889):= XJ
lemma d74: dW a6T= (P8Digits.n125 <<< 16967):= XJ
lemma d75: dW a6U= (P8Digits.n127 <<< 26863):= XJ
lemma d76: dW a6V= (0x100000000000000000000000004000000000000000100000001 <<< 32567):= XJ
lemma eai: k8.primary.stateBits= dW k8.primary.states:= by
  have h: k8.primary.states= a6N ++ a6O ++ a6P ++ a6Q ++ a6R ++ a6S ++ a6T ++ a6U ++ a6V:= rfl
  rw [h]
  simp only [cOd,d6Y,d6Z,d70,d71,d72,d73,d74,d75,d76]
  exact XJ
lemma eaj: a5q k8.primary=true:= XJ
lemma eor: v8 k8.primary=true:= by
  have ht: k8.primary.stateBits.testBit 32767=true:= XJ
  unfold v8
  rw [ht,eaj]
  simpa only [Z5,beq_iff_eq] using eai

lemma dXB: dM.o9 k8.primary :=
  dM.Cw _ (XJ)
lemma dXT : ∀ i j: C,dM.Num.permits 110 i j=true→ 0≤ dM.zO 6 (Eh k8 i j):= XJ
lemma aTV: dD.adjacent 110 0 2=true∧ 0< dM.zO 6 (Eh k8 0 2)∧ 0< dM.zO 6 (Eh k8 2 0):= XJ
end dL
end
section
namespace aY
def aif: List Nat:= [[8276,8280,8304],[8306,8312,8336],[8337,8338,8340],[8342,8344,8368],[8370,8376,8400],[8402,8408,8464],[8465,8468,8528],[8720,8721,8722],[8724,8728,8752],[8753,8760,8848],[8849,8850,8852],[8856,8880,8888]].flatten
lemma bAR: aif.all DH=true:= by
  simp only [aif,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
open cP bF f9 g4
def Lg: Data:= ⟨3,906,[[0,0,0],[0,0,2],[0,4,0],[0,4,1],[0,5,1],[1,1,1],[1,4,0],[1,4,1],[1,5,1],[2,2,0],[2,2,2],[2,3,2],[3,2,3],[3,3,3],[4,0,4],[4,1,4],[4,4,4],[5,1,5],[5,5,5]],920⟩
private def dEC: Gh:= ko [[5]]
private def cRw: Digits:= ⟨1,5,0x1d⟩
private def WJ: d7 :=
  ⟨.anchor 2 29,f5 [],⟨245,0x387c3e09076fbc0800984c08001fb80c09ff0048180bff00186c3a0a001faf8bc9ff0018884808001e9f4fff00280c0a0900fbfbff0088880a003fbfe839ff001f883c3a0950182fffff020907fffdff0209079ffe08002fffff0209001ffdff04080807bc080907fc0808004c0a0807affdff00180c0a09004fbdf9f7f81a0a07fa08020b03fd001e0b07fbddfd00182a0b07bc1a09140808003bcff9f201fe0201fe0201fe02020807b81e0b104bd9fcf608040e0b0208070b0c0920a90bfef0380a0884080807effe5208010101fe010101fe010101ff01ff0103cdfd20280ae1020801ff0101ff0101ff00b1ff517fff423e08e408002c08e208060803eff9510201b10050b1eb550102a061b10050b1e8520601a410f01050b1ef5402b20051df02030306b10101ea530018b0f80a407808008e0801aa08003e08001fdf1401020101a060a061020101b051ea02020100a362b20051efa10510f061df02030203010101010100b051e8001a0401a1e86200180101020100b0519bfff0380a01880800a9e811010102030100a20060a10060b101de510603010200a062b101de510200180203a01051e8020101010701ec010101030019b050b051df2200e303210100e1240⟩,8,DiagonalTapes.WJ⟩
private lemma aEb: WJ.check Lg=true:= XJ
private lemma a0s :
    j6 Lg WJ.source∧ f8 Lg WJ.roots=true ∧
      WJ.gd Lg 0 2=true:= XJ
def aW3: jv Lg 0 2 where
  required:= dEC
  rootIds:= cRw
  pieces:= [WJ]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨a0s.1,a0s.2.1,a0s.2.2,aEb⟩
  outer_ok:= XJ
end aY
end
section
namespace aY
def apt: List Nat:= [[1349,1350,1352],[1356,1360,1361],[1362,1364,1368],[1408,1410,1412],[1414,1424,1426],[1428,1440,1444],[1792,1793,1794],[1796,1797,1798],[1800,1801,1802],[1804,1808,1812],[1816,1856,1864],[1872,1880,1920]].flatten
lemma c4b: apt.all DK=true:= by
  simp only [apt,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
def apu: List Nat:= [[1924,1936,1940],[2304,2305,2306],[2307,2308,2309],[2310,2312,2313],[2314,2316,2320],[2321,2322,2336],[2337,2338,2340],[2344,2352,2368],[2370,2372,2374],[2376,2378,2380],[2400,2408,2432],[2434,2436,2438]].flatten
lemma c4c: apu.all DK=true:= by
  simp only [apu,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
def apv: List Nat:= [[2440,2442,2444],[2464,2468,2816],[2817,2820,2821],[2824,2825,2828],[2848,2856,2880],[2888,2944,2948],[2952,2956,3328],[3329,3332,3333],[3336,3337,3340],[3360,3364,3392],[3396,3400,3404],[3456,3460,4352]].flatten
lemma c4d: apv.all DK=true:= by
  simp only [apv,Z6,Z8,Z9,ZA,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end aY
end
section
namespace aY
open cP bF f9 g4
def Iq: Data:= ⟨722,16450,[[0,0,0],[0,0,2],[0,4,5],[0,5,5],[1,1,1],[1,1,3],[1,4,4],[1,5,4],[2,2,0],[2,2,2],[2,3,3],[3,2,2],[3,3,1],[3,3,3],[4,1,1],[4,4,4],[5,0,0],[5,5,5]],920⟩
private def dfF: Gh:= ko [[5]]
private def cBc: Digits:= ⟨1,5,0x1d⟩
private def PN: d7 :=
  ⟨.anchor 2 26,f5 [],⟨222,0x1ff8280a0a001fc8c87bfe077fc80900493cae09001fff0b5bfe001fdfa80e08001fbfba0901ccdc08001808001f28180c09520807cbfdff00180a090028080807cbfe08001c0a080028080807dc0808001bfdff040809020807dffe0802080028080800180ffdff07a8080807fc080800280a09001f4f8bfdb09c7a0a504fffff069b4dffb12cba0851040a0807fe08001fe9fdf018080807c8280a140808001febfff7ebf90501fb040d040803ee080208001e08020803dffb07ec0a0d0408020807ec08040e0803fb001a0d001e7f8a0920882c0800986808f02bffff8089fe937e0976fa0894fffdc2080101ff010101fe020803ee080103ff0101ff010101fe01020803edff02020801fe010101fe010101fe01b1fe5203e9ff23e935020204b1005101ea040601b050b051e80501020600a0110051e80403050200b050b101f954b050a01051fea062de08f08808007c08001bea12010202020401e9070201020201ea010019010300a06201df02010018030101b1ed51030500a061ec0101010304a063edec00190101ec030101010103a061ee01040201020101a060b1eb5205030200b101ee51010701ee2100e10123a1620⟩,8,DiagonalTapes.PN⟩
private lemma aBr: PN.check Iq=true:= XJ
private lemma Wi :
    j6 Iq PN.source∧ f8 Iq PN.roots=true ∧
      PN.gd Iq 0 2=true:= XJ
def aHa: jv Iq 0 2 where
  required:= dfF
  rootIds:= cBc
  pieces:= [PN]
  width:= 2
  tape:= 0x0
  complete:= XJ
  required_ok:= XJ
  pieces_ok:= by
    intro r hr
    simp only [ZB,Z7,or_false] at hr
    rcases hr with rfl
    · exact ⟨Wi.1,Wi.2.1,Wi.2.2,aBr⟩
  outer_ok:= XJ
end aY
end
end
end
end
