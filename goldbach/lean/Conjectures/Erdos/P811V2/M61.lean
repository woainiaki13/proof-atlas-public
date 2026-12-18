import Conjectures.Erdos.P811V2.BatchJX
import Conjectures.Erdos.P811V2.BatchBU
import Conjectures.Erdos.P811V2.M56
import Conjectures.Erdos.P811V2.M54
section
open Bool renaming and_eq_true → Z4, and_true → Z5, not_false → Z6, not_true → Z7
open Function renaming Injective → Z8
open List renaming flatten_cons → Z9, all_append → ZA, flatten_nil → ZB, all_nil → ZC
open Nat renaming cast_nonneg → Zz0, sub_add_cancel → Zz1
open Or renaming inr → Zz2
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 30000 in
section
section
namespace aY
open gX.Cover gX.lO nD
def cXx:List (Nat × Nat):=(bwP.flatMap fun r=>r.coeff.pairs) ++ cOn
def O1 (u:Nat):Bool:=(JN 692 4 1 u).all (fun v=>(cXx).contains (u,v))
def aiD:List Nat:= [[128,129,130],[131,132,133],[134,136,137],[138,139,140],[141,144,145],[146,148,150],[152,153,160],[161,162,163],[164,166,168],[169,170,172],[176,178,180],[184,192,193],[194,196,197],[198,200,201],[202,204,208],[210,212,216],[224,240,384],[385,386,388],[390,392,393],[394,396,400]].flatten
lemma bBb:aiD.all O1=true:=by
  simp only [aiD,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiE:List Nat:= [[401,402,404],[408,416,420],[448,450,640],[641,642,643],[644,645,646],[648,649,650],[652,656,657],[658,660,662],[664,665,672],[676,680,684],[688,692,696],[704,706,712],[714,720,722],[728,736,752],[896,897,898],[900,904,905],[906,908,912],[913,914,916],[920,1152,1153],[1154,1155,1156]].flatten
lemma bBc:aiE.all O1=true:=by
  simp only [aiE,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiF:List Nat:= [[1157,1158,1160],[1161,1162,1168],[1169,1170,1172],[1184,1185,1186],[1188,1192,1200],[1216,1218,1220],[1222,1232,1234],[1236,1248,1264],[1408,1410,1412],[1414,1424,1426],[1428,1440,1444],[1664,1665,1668],[1669,1680,1681],[1684,1696,1712],[1728,1744,1920],[1924,1936,1940],[2176,2177,2178],[2179,2180,2181],[2182,2184,2185],[2186,2188,2189]].flatten
lemma bBd:aiF.all O1=true:=by
  simp only [aiF,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiG:List Nat:= [[2192,2193,2194],[2196,2198,2200],[2208,2212,2216],[2220,2224,2228],[2232,2240,2241],[2242,2244,2245],[2246,2248,2249],[2250,2252,2256],[2260,2264,2432],[2434,2436,2438],[2440,2442,2444],[2464,2468,2688],[2689,2690,2692],[2693,2694,2696],[2700,2704,2705],[2706,2708,2712],[2752,2760,2768],[2776,2944,2948],[2952,2956,3200],[3201,3204,3205]].flatten
lemma bBe:aiG.all O1=true:=by
  simp only [aiG,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiH:List Nat:= [[3216,3217,3220],[3232,3236,3264],[3268,3280,3284],[3456,3460,4224],[4225,4226,4227],[4228,4229,4230],[4232,4233,4236],[4240,4241,4242],[4244,4256,4258],[4260,4262,4272],[4274,4276,4288],[4289,4290,4292],[4296,4304,4320],[4336,4480,4482],[4484,4486,4496],[4498,4500,4544],[4546,4736,4737],[4738,4739,4752],[4753,4754,4768],[4784,4800,4816]].flatten
lemma bBf:aiH.all O1=true:=by
  simp only [aiH,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiI:List Nat:= [[4992,4994,5008],[5010,5248,5264],[5280,5296,5312],[5328,5760,5776],[6272,6273,6274],[6275,6276,6277],[6278,6280,6281],[6284,6288,6289],[6292,6304,6308],[6320,6324,6336],[6337,6340,6344],[6528,6530,6532],[6534,6784,6785],[6800,6801,7040],[8320,8321,8322],[8323,8324,8325],[8326,8328,8329],[8330,8331,8332],[8336,8337,8338],[8340,8342,8344]].flatten
lemma bBg:aiI.all O1=true:=by
  simp only [aiI,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiJ:List Nat:= [[8352,8353,8354],[8355,8356,8358],[8360,8361,8362],[8364,8368,8370],[8376,8384,8386],[8392,8394,8400],[8402,8408,8576],[8578,8580,8582],[8584,8586,8588],[8640,8642,8832],[8833,8834,8835],[8836,8838,8840],[8842,8848,8849],[8850,8852,8856],[8864,8872,8880],[8888,9088,9090],[9096,9098,9344],[9345,9346,9347],[9348,9349,9350],[9352,9353,9354]].flatten
lemma bBh:aiJ.all O1=true:=by
  simp only [aiJ,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiK:List Nat:= [[9360,9361,9362],[9376,9377,9378],[9384,9408,9410],[9424,9426,9600],[9602,9604,9606],[9856,9857,9872],[9873,10112,10368],[10369,10370,10371],[10372,10373,10374],[10376,10378,10380],[10384,10386,10388],[10400,10404,10408],[10412,10432,10434],[10440,10442,10880],[10882,10884,10896],[11392,11393,11396],[11397,11456,12416],[12417,12418,12419],[12432,12433,12434],[12448,12450,12464]].flatten
lemma bBi:aiK.all O1=true:=by
  simp only [aiK,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiL:List Nat:= [[12466,12480,12482],[12672,12674,14464],[14465,14466,14467],[14496,16512,16513],[16514,16515,16516],[16517,16518,16520],[16521,16528,16529],[16530,16532,16536],[16544,16546,16548],[16550,16560,16562],[16564,16576,16578],[16580,16582,16592],[16594,16596,16768],[16769,16770,16772],[16776,16784,16800],[16804,16832,16834],[17024,17025,17026],[17027,17028,17029],[17032,17033,17040],[17041,17042,17044]].flatten
lemma bBj:aiL.all O1=true:=by
  simp only [aiL,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aiM:List Nat:= [[17048,17056,17060],[17072,17076,17088],[17090,17104,17106],[17280,17281,17288],[17296,17536,17540],[17568,17572,17792],[17796,18560,18561],[18562,18563,18564],[18565,18566,18592],[18596,18624,18626],[18628,18630,18816],[18820,19072,19073],[19076,19077,19136],[19584,19588,20608],[20610,20672,20674],[20864,20866,24704],[24705,24706,24707],[24708,24709,24710],[24736,24738,24740],[24742,24768,24770]].flatten
lemma bBk:aiM.all O1=true:=by
  simp only [aiM,Z9,ZB,ZA,ZC,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adP:List Nat:= [[24960,24962,25216],[25217,25218,25219],[25248,28800,28802]].flatten
lemma bmK:adP.all O1=true:=by
  simp only [adP,Z9,ZB,ZA,ZC,Z5,Z4]
  exact ⟨XJ,XJ,XJ⟩
def aTL:List Nat:=aiD ++ aiE ++ aiF ++ aiG ++ aiH ++ aiI ++ aiJ ++ aiK ++ aiL ++ aiM ++ adP
lemma dKQ:aTL.all O1=true:=by
  simp only [aTL,ZA,bBb,bBc,bBd,bBe,bBf,bBg,bBh,bBi,bBj,bBk,bmK,Bool.and_self]
lemma cNg :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=>kN.testBit u && u.testBit 7)=aTL:=XJ
lemma e9f {u v:Nat} (hc:n8.testBit u=true) (ht:kN.testBit u=true)
    (hu:u.testBit 7=true) (hv:v∈JN 692 4 1 u) :
    (u,v)∈(bwP.flatMap fun r=>r.coeff.pairs)∨(u,v)∈cOn:=by
  have uh:u∈aTL:=by
    rw [← cNg]
    exact List.mem_filter.mpr ⟨a5D hc,by simp [ht,hu]⟩
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKQ _ uh) _ hv
  simpa [cXx,List.contains_iff_mem] using h
end aY
end
end
end
end
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
namespace dL
lemma dLm:zY jt=true:=by
  have h:jt.primary.stateChunks.toList= [a6W,a6X,a6Y,a6Z,a70,a71,a72,a73,a74,a75,a19,a1a,a1b,a1c]:=rfl
  rw [zY,h]
  simp only [eos,List.all_cons,List.all_nil,dLB,dLC,dLD,dLE,dLF,dLG,dLH,dLI,dLJ,dLK,dy6,dy7,dy8,dy9,Bool.and_self]
lemma dXI:zY jX=true:=by
  have h:jX.primary.stateChunks.toList= [abx,aby,abz,abA,abB,abC,abD,abE,abF,abG,a7g,a7h]:=rfl
  rw [zY,h]
  simp only [evP,List.all_cons,List.all_nil,dXJ,dXK,dXL,dXM,dXN,dXO,dXP,dXQ,dXR,dXS,dLV,dLW,Bool.and_self]
lemma dLl: zY k8=true:= by
  have h: k8.primary.stateChunks.toList= [a6N,a6O,a6P,a6Q,a6R,a6S,a6T,a6U,a6V]:= rfl
  rw [zY,h]
  simp only [eor,List.all_cons,List.all_nil,dLs,dLt,dLu,dLv,dLw,dLx,dLy,dLz,dLA,Bool.and_self]
end dL
end
end
open Bool renaming and_eq_true → Z4, and_true → Z5, and_self → Z6
open List renaming all_append → Z8, flatten_cons → Z9, flatten_nil → ZA, all_nil → ZB, not_mem_nil → ZC, mem_cons → Zz0, mem_append → Zz1, contains_iff_mem → Zz2
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 30000 in
section
section
namespace D5
open dD
def failures:List Nat:=aE.words 14 110 0xaf06d50ef077c003c06b019c03d00bc01f0e642b60acc2ad0a5c28f09ac26703d807e01ec06f00fd6f01d646f40e7839b0be82f90bd82ee0af42b70abc29f09ec26f03f80f703bc07f5cf17355c5d6f11d7475b1bf06f51b5c6cf0ef83bd0eec39f0bf82fb0bdc2ef0afc27f07f80ff6ef177a5cf973d5cdd71f5bcc7de1f7477d1dec75f1bf46f71bbc6df0ff83bf0bfc1ff6ef5b9f67f977e5ded7775cfd6f73f747fe1f7c77f1bfc3ff7f75bfe6efd9ff5ff977f3f7c7fff7f9fdf6fffdff
def caps:List Nat:= [5907,684,4060]
def Embeds (m n:Nat) (f:Col→ Col):Prop:=
  Inj f∧Onto f∧ ∀ i j,adjacent m i j=true→adjacent n (f i) (f j)=true
instance (m n:Nat) (f:Col→ Col):Decidable (Embeds m n f):=
  inferInstanceAs (Decidable (_∧_))
private def word (chunk j:Nat):Nat:=
  (chunk >>> (32* j)) &&& 4294967295
private def row (m:Nat):Nat:=
  word (chunk (m / 1024) ((m % 1024) / 64)) (m % 64)
private def target (r:Nat):Nat:=r % 32768
private def permutation (r:Nat) (i:Col):Col:=
  ⟨((r / 32768 % 65536) / 6^i.val) % 6,Nat.mod_lt _ (by decide)⟩
private def b2P (m r:Nat):Bool:=
  if r.testBit 31 then
    decide (target r∈failures∧Renames m (target r) (permutation r))
  else
    decide (target r∈caps∧Embeds m (target r) (permutation r))
private def jT (start data:Nat):Bool:=
  (List.range 64).all (fun j=>b2P (start+ j) (word data j))
private lemma dk5 :
    jT 0 dqS=true:=XJ
private lemma dk6 :
    jT 64 dqT=true:=XJ
private lemma dk7 :
    jT 128 dqU=true:=XJ
private lemma dk8 :
    jT 192 dqV=true:=XJ
private lemma dk9 :
    jT 256 dqW=true:=XJ
private lemma dka :
    jT 320 dqX=true:=XJ
private lemma dkb :
    jT 384 dqY=true:=XJ
private lemma dkc :
    jT 448 dqZ=true:=XJ
private lemma eGl (i:Fin 8) :
    jT (1024* 0+ 64* i.val) (chunk 0 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 0 0=dqS from rfl]
    exact dk5
  · rw [show chunk 0 1=dqT from rfl]
    exact dk6
  · rw [show chunk 0 2=dqU from rfl]
    exact dk7
  · rw [show chunk 0 3=dqV from rfl]
    exact dk8
  · rw [show chunk 0 4=dqW from rfl]
    exact dk9
  · rw [show chunk 0 5=dqX from rfl]
    exact dka
  · rw [show chunk 0 6=dqY from rfl]
    exact dkb
  · rw [show chunk 0 7=dqZ from rfl]
    exact dkc
private lemma dkd :
    jT 1024 dr1=true:=XJ
private lemma dke :
    jT 1088 dr2=true:=XJ
private lemma dkf :
    jT 1152 dr3=true:=XJ
private lemma dkg :
    jT 1216 dr4=true:=XJ
private lemma dkh :
    jT 1280 dr5=true:=XJ
private lemma dki :
    jT 1344 dr6=true:=XJ
private lemma dkj :
    jT 1408 dr7=true:=XJ
private lemma dkl :
    jT 1472 dr8=true:=XJ
private lemma eGm (i:Fin 8) :
    jT (1024* 1+ 64* i.val) (chunk 1 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 1 0=dr1 from rfl]
    exact dkd
  · rw [show chunk 1 1=dr2 from rfl]
    exact dke
  · rw [show chunk 1 2=dr3 from rfl]
    exact dkf
  · rw [show chunk 1 3=dr4 from rfl]
    exact dkg
  · rw [show chunk 1 4=dr5 from rfl]
    exact dkh
  · rw [show chunk 1 5=dr6 from rfl]
    exact dki
  · rw [show chunk 1 6=dr7 from rfl]
    exact dkj
  · rw [show chunk 1 7=dr8 from rfl]
    exact dkl
private lemma dkm :
    jT 2048 dr9=true:=XJ
private lemma dkn :
    jT 2112 dra=true:=XJ
private lemma dko :
    jT 2176 drb=true:=XJ
private lemma dkp :
    jT 2240 drc=true:=XJ
private lemma dkq :
    jT 2304 drd=true:=XJ
private lemma dkr :
    jT 2368 dre=true:=XJ
private lemma dks :
    jT 2432 drf=true:=XJ
private lemma dkt :
    jT 2496 drg=true:=XJ
private lemma eGn (i:Fin 8) :
    jT (1024* 2+ 64* i.val) (chunk 2 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 2 0=dr9 from rfl]
    exact dkm
  · rw [show chunk 2 1=dra from rfl]
    exact dkn
  · rw [show chunk 2 2=drb from rfl]
    exact dko
  · rw [show chunk 2 3=drc from rfl]
    exact dkp
  · rw [show chunk 2 4=drd from rfl]
    exact dkq
  · rw [show chunk 2 5=dre from rfl]
    exact dkr
  · rw [show chunk 2 6=drf from rfl]
    exact dks
  · rw [show chunk 2 7=drg from rfl]
    exact dkt
private lemma dku :
    jT 3072 drh=true:=XJ
private lemma dkv :
    jT 3136 dri=true:=XJ
private lemma dkw :
    jT 3200 drj=true:=XJ
private lemma dkx :
    jT 3264 drk=true:=XJ
private lemma dky :
    jT 3328 drl=true:=XJ
private lemma dkz :
    jT 3392 drm=true:=XJ
private lemma dkA :
    jT 3456 drn=true:=XJ
private lemma dkB :
    jT 3520 dro=true:=XJ
private lemma eGo (i:Fin 8) :
    jT (1024* 3+ 64* i.val) (chunk 3 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 3 0=drh from rfl]
    exact dku
  · rw [show chunk 3 1=dri from rfl]
    exact dkv
  · rw [show chunk 3 2=drj from rfl]
    exact dkw
  · rw [show chunk 3 3=drk from rfl]
    exact dkx
  · rw [show chunk 3 4=drl from rfl]
    exact dky
  · rw [show chunk 3 5=drm from rfl]
    exact dkz
  · rw [show chunk 3 6=drn from rfl]
    exact dkA
  · rw [show chunk 3 7=dro from rfl]
    exact dkB
private lemma dkC :
    jT 4096 drp=true:=XJ
private lemma dkD :
    jT 4160 drq=true:=XJ
private lemma dkE :
    jT 4224 drr=true:=XJ
private lemma dkF :
    jT 4288 drt=true:=XJ
private lemma dkG :
    jT 4352 dru=true:=XJ
private lemma dkH :
    jT 4416 drw=true:=XJ
private lemma dkI :
    jT 4480 drx=true:=XJ
private lemma dkJ :
    jT 4544 drz=true:=XJ
private lemma eGp (i:Fin 8) :
    jT (1024* 4+ 64* i.val) (chunk 4 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 4 0=drp from rfl]
    exact dkC
  · rw [show chunk 4 1=drq from rfl]
    exact dkD
  · rw [show chunk 4 2=drr from rfl]
    exact dkE
  · rw [show chunk 4 3=drt from rfl]
    exact dkF
  · rw [show chunk 4 4=dru from rfl]
    exact dkG
  · rw [show chunk 4 5=drw from rfl]
    exact dkH
  · rw [show chunk 4 6=drx from rfl]
    exact dkI
  · rw [show chunk 4 7=drz from rfl]
    exact dkJ
private lemma dkK :
    jT 5120 drA=true:=XJ
private lemma dkL :
    jT 5184 drB=true:=XJ
private lemma dkM :
    jT 5248 drC=true:=XJ
private lemma dkN :
    jT 5312 drD=true:=XJ
private lemma dkO :
    jT 5376 drE=true:=XJ
private lemma dkP :
    jT 5440 drF=true:=XJ
private lemma dkQ :
    jT 5504 drG=true:=XJ
private lemma dkR :
    jT 5568 drH=true:=XJ
private lemma eGq (i:Fin 8) :
    jT (1024* 5+ 64* i.val) (chunk 5 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 5 0=drA from rfl]
    exact dkK
  · rw [show chunk 5 1=drB from rfl]
    exact dkL
  · rw [show chunk 5 2=drC from rfl]
    exact dkM
  · rw [show chunk 5 3=drD from rfl]
    exact dkN
  · rw [show chunk 5 4=drE from rfl]
    exact dkO
  · rw [show chunk 5 5=drF from rfl]
    exact dkP
  · rw [show chunk 5 6=drG from rfl]
    exact dkQ
  · rw [show chunk 5 7=drH from rfl]
    exact dkR
private lemma dkS :
    jT 6144 drI=true:=XJ
private lemma dkT :
    jT 6208 drJ=true:=XJ
private lemma dkU :
    jT 6272 drK=true:=XJ
private lemma dkV :
    jT 6336 drL=true:=XJ
private lemma dkW :
    jT 6400 drM=true:=XJ
private lemma dkX :
    jT 6464 drN=true:=XJ
private lemma dkY :
    jT 6528 drO=true:=XJ
private lemma dkZ :
    jT 6592 drP=true:=XJ
private lemma eGr (i:Fin 8) :
    jT (1024* 6+ 64* i.val) (chunk 6 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 6 0=drI from rfl]
    exact dkS
  · rw [show chunk 6 1=drJ from rfl]
    exact dkT
  · rw [show chunk 6 2=drK from rfl]
    exact dkU
  · rw [show chunk 6 3=drL from rfl]
    exact dkV
  · rw [show chunk 6 4=drM from rfl]
    exact dkW
  · rw [show chunk 6 5=drN from rfl]
    exact dkX
  · rw [show chunk 6 6=drO from rfl]
    exact dkY
  · rw [show chunk 6 7=drP from rfl]
    exact dkZ
private lemma dl0 :
    jT 7168 drQ=true:=XJ
private lemma dl1 :
    jT 7232 drR=true:=XJ
private lemma dl2 :
    jT 7296 drS=true:=XJ
private lemma dl3 :
    jT 7360 drT=true:=XJ
private lemma dl4 :
    jT 7424 drU=true:=XJ
private lemma dl5 :
    jT 7488 drV=true:=XJ
private lemma dl6 :
    jT 7552 drW=true:=XJ
private lemma dl7 :
    jT 7616 drX=true:=XJ
private lemma eGs (i:Fin 8) :
    jT (1024* 7+ 64* i.val) (chunk 7 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 7 0=drQ from rfl]
    exact dl0
  · rw [show chunk 7 1=drR from rfl]
    exact dl1
  · rw [show chunk 7 2=drS from rfl]
    exact dl2
  · rw [show chunk 7 3=drT from rfl]
    exact dl3
  · rw [show chunk 7 4=drU from rfl]
    exact dl4
  · rw [show chunk 7 5=drV from rfl]
    exact dl5
  · rw [show chunk 7 6=drW from rfl]
    exact dl6
  · rw [show chunk 7 7=drX from rfl]
    exact dl7
private lemma dl8 :
    jT 8192 drY=true:=XJ
private lemma dl9 :
    jT 8256 drZ=true:=XJ
private lemma dla :
    jT 8320 ds0=true:=XJ
private lemma dlb :
    jT 8384 ds1=true:=XJ
private lemma dlc :
    jT 8448 ds2=true:=XJ
private lemma dld :
    jT 8512 ds3=true:=XJ
private lemma dlf :
    jT 8576 ds4=true:=XJ
private lemma dlg :
    jT 8640 ds5=true:=XJ
private lemma eGt (i:Fin 8) :
    jT (1024* 8+ 64* i.val) (chunk 8 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 8 0=drY from rfl]
    exact dl8
  · rw [show chunk 8 1=drZ from rfl]
    exact dl9
  · rw [show chunk 8 2=ds0 from rfl]
    exact dla
  · rw [show chunk 8 3=ds1 from rfl]
    exact dlb
  · rw [show chunk 8 4=ds2 from rfl]
    exact dlc
  · rw [show chunk 8 5=ds3 from rfl]
    exact dld
  · rw [show chunk 8 6=ds4 from rfl]
    exact dlf
  · rw [show chunk 8 7=ds5 from rfl]
    exact dlg
private lemma dlh :
    jT 9216 ds6=true:=XJ
private lemma dli :
    jT 9280 ds7=true:=XJ
private lemma dlj :
    jT 9344 ds8=true:=XJ
private lemma dlk :
    jT 9408 ds9=true:=XJ
private lemma dlm :
    jT 9472 dsa=true:=XJ
private lemma dln :
    jT 9536 dsb=true:=XJ
private lemma dlp :
    jT 9600 dsc=true:=XJ
private lemma dlq :
    jT 9664 dsd=true:=XJ
private lemma eGu (i:Fin 8) :
    jT (1024* 9+ 64* i.val) (chunk 9 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 9 0=ds6 from rfl]
    exact dlh
  · rw [show chunk 9 1=ds7 from rfl]
    exact dli
  · rw [show chunk 9 2=ds8 from rfl]
    exact dlj
  · rw [show chunk 9 3=ds9 from rfl]
    exact dlk
  · rw [show chunk 9 4=dsa from rfl]
    exact dlm
  · rw [show chunk 9 5=dsb from rfl]
    exact dln
  · rw [show chunk 9 6=dsc from rfl]
    exact dlp
  · rw [show chunk 9 7=dsd from rfl]
    exact dlq
private lemma dlr :
    jT 10240 dsf=true:=XJ
private lemma dls :
    jT 10304 dsg=true:=XJ
private lemma dlt :
    jT 10368 dsh=true:=XJ
private lemma dlu :
    jT 10432 dsi=true:=XJ
private lemma dlv :
    jT 10496 dsj=true:=XJ
private lemma dlw :
    jT 10560 dsk=true:=XJ
private lemma dlx :
    jT 10624 dsn=true:=XJ
private lemma dly :
    jT 10688 dso=true:=XJ
private lemma eGv (i:Fin 8) :
    jT (1024* 10+ 64* i.val) (chunk 10 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 10 0=dsf from rfl]
    exact dlr
  · rw [show chunk 10 1=dsg from rfl]
    exact dls
  · rw [show chunk 10 2=dsh from rfl]
    exact dlt
  · rw [show chunk 10 3=dsi from rfl]
    exact dlu
  · rw [show chunk 10 4=dsj from rfl]
    exact dlv
  · rw [show chunk 10 5=dsk from rfl]
    exact dlw
  · rw [show chunk 10 6=dsn from rfl]
    exact dlx
  · rw [show chunk 10 7=dso from rfl]
    exact dly
private lemma dlz :
    jT 11264 dsp=true:=XJ
private lemma dlA :
    jT 11328 dsq=true:=XJ
private lemma dlB :
    jT 11392 dss=true:=XJ
private lemma dlC :
    jT 11456 dsv=true:=XJ
private lemma dlD :
    jT 11520 dsw=true:=XJ
private lemma dlE :
    jT 11584 dsx=true:=XJ
private lemma dlF :
    jT 11648 dsy=true:=XJ
private lemma dlG :
    jT 11712 dsz=true:=XJ
private lemma eGw (i:Fin 8) :
    jT (1024* 11+ 64* i.val) (chunk 11 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 11 0=dsp from rfl]
    exact dlz
  · rw [show chunk 11 1=dsq from rfl]
    exact dlA
  · rw [show chunk 11 2=dss from rfl]
    exact dlB
  · rw [show chunk 11 3=dsv from rfl]
    exact dlC
  · rw [show chunk 11 4=dsw from rfl]
    exact dlD
  · rw [show chunk 11 5=dsx from rfl]
    exact dlE
  · rw [show chunk 11 6=dsy from rfl]
    exact dlF
  · rw [show chunk 11 7=dsz from rfl]
    exact dlG
private lemma dlH :
    jT 12288 dsB=true:=XJ
private lemma dlI :
    jT 12352 dsC=true:=XJ
private lemma dlJ :
    jT 12416 dsD=true:=XJ
private lemma dlK :
    jT 12480 dsE=true:=XJ
private lemma dlL :
    jT 12544 dsF=true:=XJ
private lemma dlM :
    jT 12608 dsG=true:=XJ
private lemma dlN :
    jT 12672 dsH=true:=XJ
private lemma dlO :
    jT 12736 dsI=true:=XJ
private lemma eGx (i:Fin 8) :
    jT (1024* 12+ 64* i.val) (chunk 12 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 12 0=dsB from rfl]
    exact dlH
  · rw [show chunk 12 1=dsC from rfl]
    exact dlI
  · rw [show chunk 12 2=dsD from rfl]
    exact dlJ
  · rw [show chunk 12 3=dsE from rfl]
    exact dlK
  · rw [show chunk 12 4=dsF from rfl]
    exact dlL
  · rw [show chunk 12 5=dsG from rfl]
    exact dlM
  · rw [show chunk 12 6=dsH from rfl]
    exact dlN
  · rw [show chunk 12 7=dsI from rfl]
    exact dlO
private lemma eB5 :
    jT 13312 dsJ=true:=XJ
private lemma eB6 :
    jT 13376 dsK=true:=XJ
private lemma eB7 :
    jT 13440 dsL=true:=XJ
private lemma eB8 :
    jT 13504 dsM=true:=XJ
private lemma eB9 :
    jT 13568 dsN=true:=XJ
private lemma eBa :
    jT 13632 dsO=true:=XJ
private lemma eBb :
    jT 13696 dsP=true:=XJ
private lemma eBc :
    jT 13760 dsQ=true:=XJ
private lemma eGy (i:Fin 8) :
    jT (1024* 13+ 64* i.val) (chunk 13 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 13 0=dsJ from rfl]
    exact eB5
  · rw [show chunk 13 1=dsK from rfl]
    exact eB6
  · rw [show chunk 13 2=dsL from rfl]
    exact eB7
  · rw [show chunk 13 3=dsM from rfl]
    exact eB8
  · rw [show chunk 13 4=dsN from rfl]
    exact eB9
  · rw [show chunk 13 5=dsO from rfl]
    exact eBa
  · rw [show chunk 13 6=dsP from rfl]
    exact eBb
  · rw [show chunk 13 7=dsQ from rfl]
    exact eBc
private lemma eBd :
    jT 14336 dsS=true:=XJ
private lemma eBe :
    jT 14400 dsT=true:=XJ
private lemma eBf :
    jT 14464 dsU=true:=XJ
private lemma eBg :
    jT 14528 dsV=true:=XJ
private lemma eBh :
    jT 14592 dsW=true:=XJ
private lemma eBi :
    jT 14656 dsX=true:=XJ
private lemma eBj :
    jT 14720 dsY=true:=XJ
private lemma eBk :
    jT 14784 dsZ=true:=XJ
private lemma eGz (i:Fin 8) :
    jT (1024* 14+ 64* i.val) (chunk 14 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 14 0=dsS from rfl]
    exact eBd
  · rw [show chunk 14 1=dsT from rfl]
    exact eBe
  · rw [show chunk 14 2=dsU from rfl]
    exact eBf
  · rw [show chunk 14 3=dsV from rfl]
    exact eBg
  · rw [show chunk 14 4=dsW from rfl]
    exact eBh
  · rw [show chunk 14 5=dsX from rfl]
    exact eBi
  · rw [show chunk 14 6=dsY from rfl]
    exact eBj
  · rw [show chunk 14 7=dsZ from rfl]
    exact eBk
private lemma eBl :
    jT 15360 dt0=true:=XJ
private lemma eBm :
    jT 15424 dt1=true:=XJ
private lemma eBn :
    jT 15488 dt2=true:=XJ
private lemma eBo :
    jT 15552 dt3=true:=XJ
private lemma eBp :
    jT 15616 dt4=true:=XJ
private lemma eBq :
    jT 15680 dt5=true:=XJ
private lemma eBr :
    jT 15744 dt6=true:=XJ
private lemma eBs :
    jT 15808 dt7=true:=XJ
private lemma eGA (i:Fin 8) :
    jT (1024* 15+ 64* i.val) (chunk 15 i.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · rw [show chunk 15 0=dt0 from rfl]
    exact eBl
  · rw [show chunk 15 1=dt1 from rfl]
    exact eBm
  · rw [show chunk 15 2=dt2 from rfl]
    exact eBn
  · rw [show chunk 15 3=dt3 from rfl]
    exact eBo
  · rw [show chunk 15 4=dt4 from rfl]
    exact eBp
  · rw [show chunk 15 5=dt5 from rfl]
    exact eBq
  · rw [show chunk 15 6=dt6 from rfl]
    exact eBr
  · rw [show chunk 15 7=dt7 from rfl]
    exact eBs
private lemma checked (i:Fin 16) (j:Fin 8) :
    jT (1024* i.val+ 64* j.val) (chunk i.val j.val)=true:=by
  have lt:=i.isLt
  interval_cases i.val
  · exact eGl j
  · exact eGm j
  · exact eGn j
  · exact eGo j
  · exact eGp j
  · exact eGq j
  · exact eGr j
  · exact eGs j
  · exact eGt j
  · exact eGu j
  · exact eGv j
  · exact eGw j
  · exact eGx j
  · exact eGy j
  · exact eGz j
  · exact eGA j
private lemma ekK {m:Nat} (h:m &&& 15871=m):b2P m (row m)=true:=by
  have bound:m≤15871:=h ▸ Nat.and_le_right
  have hb:m.testBit 9=false:=by
    have hb:=congrArg (fun n:Nat=>n.testBit 9) h
    have base: (15871:Nat).testBit 9=false:=by decide
    simpa only [Nat.testBit_and,base,Bool.and_false] using hb.symm
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb
  have notOne : ¬ m / 512 % 2=1:=of_decide_eq_false hb
  have hi:m / 1024< 16:=by omega
  have hj:m % 1024< 512:=by omega
  have hpart: (m % 1024) / 64< 8:=by omega
  have hoff:m % 64∈List.range 64:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have verify:=List.all_eq_true.mp
    (checked ⟨m / 1024,hi⟩ ⟨(m % 1024) / 64,hpart⟩) (m % 64) hoff
  change b2P (1024* (m / 1024)+ 64* ((m % 1024) / 64)+ m % 64)
    (word (chunk (m / 1024) ((m % 1024) / 64)) (m % 64))=true at verify
  have index: 1024* (m / 1024)+ 64* ((m % 1024) / 64)+ m % 64=m:=by omega
  simpa only [index,row] using verify
lemma cDg {m:Nat} (h:m &&& 15871=m) :
    (∃ n∈caps, ∃ f,Embeds m n f)∨ ∃ n∈failures, ∃ f,Renames m n f:=by
  have check:=ekK h
  unfold b2P at check
  by_cases bad: (row m).testBit 31=true
  · rw [if_pos bad] at check
    exact Or.inr ⟨_,(of_decide_eq_true check).1,_,(of_decide_eq_true check).2⟩
  · rw [if_neg bad] at check
    exact Or.inl ⟨_,(of_decide_eq_true check).1,_,(of_decide_eq_true check).2⟩
end D5
end
end
end
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 30000 in
section
section
namespace aY
open gX.Cover gX.lO
def cXz:List (Nat × Nat):=(bwQ.flatMap fun r=>r.coeff.pairs) ++ cOo
def lD (u:Nat):Bool:=(a0G 920 2 3 u).all (fun v=>(cXz).contains (u,v))
def aYh:List Nat:=aE.deltas 2 12 512 0x955554
lemma c4t:aYh.all lD=true:=XJ
def aYi:List Nat:=aE.deltas 3 12 526 0x24f292250
lemma c4u:aYi.all lD=true:=XJ
def aYj:List Nat:=aE.deltas 4 12 548 0x184314312110
lemma c4v:aYj.all lD=true:=XJ
def aYk:List Nat:=aE.deltas 3 12 578 0xc4e251248
lemma c4w:aYk.all lD=true:=XJ
def aYl:List Nat:=aE.deltas 4 12 608 0x111188842110
lemma c4x:aYl.all lD=true:=XJ
def aYm:List Nat:=aE.deltas 3 12 645 0x491311288
lemma c4y:aYm.all lD=true:=XJ
def aYn:List Nat:=aE.deltas 4 12 665 0x262844444470
lemma c4z:aYn.all lD=true:=XJ
def aYo:List Nat:=aE.deltas 5 12 720 0x84210861041840
lemma c4A:aYo.all lD=true:=XJ
def aYp:List Nat:=aE.deltas 3 12 776 0xe62252448
lemma c4B:aYp.all lD=true:=XJ
def aYq:List Nat:=aE.deltas 4 12 804 0x262628444440
lemma c4C:aYq.all lD=true:=XJ
def aL5:List Nat:= [856,864,872,896,897,898,900,902,904,905,906,908]
lemma bBs:aL5.all lD=true:=XJ
def aL6:List Nat:= [912,913,914,916,920,1536,1537,1538,1540,1541,1542,1544]
lemma bBt:aL6.all lD=true:=XJ
def aL7:List Nat:=aV.unpack 11 12 0xc9190720630c418630a611c2183305609
lemma bBu:aL7.all lD=true:=XJ
def aL8:List Nat:=aV.unpack 11 12 0xd23a4342e84d03a0338660cb194728649
lemma bBv:aL8.all lD=true:=XJ
def aL9:List Nat:=aV.unpack 11 12 0xe11c1b82f04e05c07806d0d81ac350694
lemma bBw:aL9.all lD=true:=XJ
def aLa:List Nat:=aV.unpack 11 12 0xf01d63a8748e81c638a711e21c3385709
lemma bBx:aLa.all lD=true:=XJ
def aLb:List Nat:= [1924,1936,1940,2560,2561,2562,2564,2565,2566,2568,2569,2572]
lemma bBy:aLb.all lD=true:=XJ
def aLc:List Nat:=aE.deltas 5 12 2576 0x384e1c210410420
lemma bBz:aLc.all lD=true:=XJ
def aLd:List Nat:=aE.deltas 5 12 2641 0x882110438420e0
lemma bBA:aLd.all lD=true:=XJ
def aLe:List Nat:=aE.deltas 6 12 2700 0x68208228102041100
lemma bBB:aLe.all lD=true:=XJ
def aLf:List Nat:=aE.deltas 6 12 2820 0x104e08608503043040
lemma bBC:aLf.all lD=true:=XJ
def aLg:List Nat:= [2956,3584,3585,4608,4609,4610,4611,4612,4614,4616,4617,4618]
lemma bBD:aLg.all lD=true:=XJ
def aLh:List Nat:=aE.deltas 4 12 4620 0x717171861140
lemma bBE:aLh.all lD=true:=XJ
def aLi:List Nat:=aE.deltas 5 12 4672 0x7042d0843084200
lemma bBF:aLi.all lD=true:=XJ
def aLj:List Nat:=aE.deltas 6 12 4784 0x41082041041c10400
lemma bBG:aLj.all lD=true:=XJ
def aLk:List Nat:=aE.deltas 7 12 4876 0x1c0a40810204060204200
lemma bBH:aLk.all lD=true:=XJ
def aLl:List Nat:= [5010,5632,5633,5634,5636,5640,5648,5649,5664,5680,5696,5712]
lemma bBI:aLl.all lD=true:=XJ
def aLm:List Nat:= [5760,5776,5888,5889,5890,5892,5896,5904,6656,6657,6664,6665]
lemma bBJ:aLm.all lD=true:=XJ
def aLn:List Nat:=aE.deltas 7 12 6672 0xee04381de04781d01c080
lemma bBK:aLn.all lD=true:=XJ
def aLo:List Nat:= [7680,7681,8704,8705,8706,8707,8708,8710,8712,8713,8714,8720]
lemma bBL:aLo.all lD=true:=XJ
def aLp:List Nat:=aE.deltas 4 12 8721 0x871717184210
lemma bBM:aLp.all lD=true:=XJ
def aLq:List Nat:=aE.deltas 5 12 8776 0x844208421c2300
lemma bBN:aLq.all lD=true:=XJ
def aLr:List Nat:=aE.deltas 7 12 8848 0x20640810204040404080
lemma bBO:aLr.all lD=true:=XJ
def aLs:List Nat:=aE.deltas 6 12 8963 0x860b8218216041140
lemma bBP:aLs.all lD=true:=XJ
def aLt:List Nat:=aE.deltas 7 12 9728 0xde04781d01c087021c080
lemma bBQ:aLt.all lD=true:=XJ
def aLu:List Nat:=aV.unpack 14 12 0xa882a10a826a08a812a02a806a009e027099c22701
lemma bBR:aLu.all lD=true:=XJ
def aLv:List Nat:=aV.unpack 14 12 0xb802b08ac02a90aa22a84aa0aa81aa02a48a902a28
lemma bBS:aLv.all lD=true:=XJ
def aLw:List Nat:=aV.unpack 15 12 0x8409080e10142018400e805d0036016c00c8059002e01
lemma bBT:aLw.all lD=true:=XJ
def aLx:List Nat:=aV.unpack 15 12 0x8431085210942118421083210542098411081e1034205
lemma bBU:aLx.all lD=true:=XJ
def aLy:List Nat:=aV.unpack 15 12 0x846108b2114c228844d08961124223844508861104219
lemma bBV:aLy.all lD=true:=XJ
def aLz:List Nat:=aV.unpack 15 12 0x8493092212342458489090e1214241848108e211a4231
lemma bBW:aLz.all lD=true:=XJ
def aLA:List Nat:=aV.unpack 15 12 0x850109c2134426484c50986130425884a50946128424a
lemma bBX:aLA.all lD=true:=XJ
def aLB:List Nat:=aV.unpack 15 12 0x85290a4a148c29085130a22143428585090a0e1414281
lemma bBY:aLB.all lD=true:=XJ
def aLC:List Nat:=aV.unpack 15 12 0x86050c0618042d285a10b0a16042b485610a921504298
lemma bBZ:aLC.all lD=true:=XJ
def aLD:List Nat:=aV.unpack 15 12 0x86410c62188c31086190c2a184c308860d0c161824303
lemma bC0:aLD.all lD=true:=XJ
def aLE:List Nat:=aV.unpack 15 12 0x87110e121c1438187010d2a1a4434286810cb21944324
lemma bC1:aLE.all lD=true:=XJ
def aLF:List Nat:=aV.unpack 15 12 0x8ca31942320c6408c29184630846058c0918063004390
lemma bC2:aLF.all lD=true:=XJ
def aLG:List Nat:=aV.unpack 15 12 0x941928265044a059409280650047408e0b1c12380c700
lemma bC3:aLG.all lD=true:=XJ
def aLH:List Nat:=aV.unpack 15 12 0xa40138067004ac0950b2a12540ca8094932922520ca40
lemma bC4:aLH.all lD=true:=XJ
def aLI:List Nat:=aV.unpack 15 12 0xa6034c02918d230a44348829095211a421480e9015201
lemma bC5:aLI.all lD=true:=XJ
def aLJ:List Nat:=aV.unpack 15 12 0xc411880f1016201c4016806d005601ac014c82981d302
lemma bC6:aLJ.all lD=true:=XJ
def aLK:List Nat:=aV.unpack 15 12 0xcc018a83141e282c5038a03114e228c44388831056209
lemma bC7:aLK.all lD=true:=XJ
def aLL:List Nat:= [26113,27136,27137,29184,29185]
lemma bC8:aLL.all lD=true:=XJ
def aTN:List Nat:=aYh ++ aYi ++ aYj ++ aYk ++ aYl ++ aYm ++ aYn ++ aYo ++ aYp ++ aYq ++ aL5 ++ aL6 ++ aL7 ++ aL8 ++ aL9 ++ aLa ++ aLb ++ aLc ++ aLd ++ aLe ++ aLf ++ aLg ++ aLh ++ aLi ++ aLj ++ aLk ++ aLl ++ aLm ++ aLn ++ aLo ++ aLp ++ aLq ++ aLr ++ aLs ++ aLt ++ aLu ++ aLv ++ aLw ++ aLx ++ aLy ++ aLz ++ aLA ++ aLB ++ aLC ++ aLD ++ aLE ++ aLF ++ aLG ++ aLH ++ aLI ++ aLJ ++ aLK ++ aLL
lemma dKS:aTN.all lD=true:=by
  simp only [aTN,Z8,c4t,c4u,c4v,c4w,c4x,c4y,c4z,c4A,c4B,c4C,bBs,bBt,bBu,bBv,bBw,bBx,bBy,bBz,bBA,bBB,bBC,bBD,bBE,bBF,bBG,bBH,bBI,bBJ,bBK,bBL,bBM,bBN,bBO,bBP,bBQ,bBR,bBS,bBT,bBU,bBV,bBW,bBX,bBY,bBZ,bC0,bC1,bC2,bC3,bC4,bC5,bC6,bC7,bC8,Z6]
lemma cNh :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=>u.testBit 9)=aTN:=XJ
lemma e9h {u v:Nat} (hc:n8.testBit u=true)
    (hu:u.testBit 9=true) (hv:v∈a0G 920 2 3 u) :
    (u,v)∈(bwQ.flatMap fun r=>r.coeff.pairs)∨(u,v)∈cOo:=by
  have uh:u∈aTN:=by
    rw [← cNh]
    exact List.mem_filter.mpr ⟨a5D hc,hu⟩
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKS _ uh) _ hv
  simpa [cXz,Zz2] using h
end aY
end
section
namespace aY
open gX.Cover gX.lO
def cox:List (Nat × Nat):=(aQ4.flatMap fun r=>r.coeff.pairs) ++ cfa
def LO (u:Nat):Bool:=(K5 1880 0 4 u).all (fun v=>(cox).contains (u,v))
def adD:List Nat:= [[8,9,10],[11,12,13],[14,24,25],[26,28,40],[41,42,43],[44,56,60],[72,73,74],[76,77,88],[90,104,106],[108,120,136],[137,138,139],[140,141,152],[153,168,169],[170,172,184],[200,201,202],[204,216,264],[265,266,268],[270,280,281],[296,298,300],[312,328,330]].flatten
lemma bmA:adD.all LO=true:=by
  simp only [adD,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adG:List Nat:= [[332,344,360],[392,393,394],[396,408,520],[521,522,524],[526,536,537],[552,553,556],[568,584,585],[586,600,616],[632,648,649],[650,652,664],[665,680,684],[696,712,714],[728,776,777],[778,780,782],[792,793,808],[812,824,840],[842,856,872],[904,905,906],[908,920,1032],[1033,1034,1035]].flatten
lemma bmB:adG.all LO=true:=by
  simp only [adG,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adH:List Nat:= [[1036,1038,1048],[1050,1064,1065],[1066,1068,1080],[1096,1097,1098],[1100,1112,1114],[1128,1132,1144],[1160,1161,1162],[1192,1288,1289],[1290,1292,1294],[1304,1320,1324],[1336,1352,1354],[1356,1368,1544],[1545,1546,1548],[1560,1608,1609],[1624,1800,1801],[1802,1804,1816],[1864,1880,2056],[2057,2058,2060],[2061,2072,2074],[2088,2089,2092]].flatten
lemma bmC:adH.all LO=true:=by
  simp only [adH,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adI:List Nat:= [[2104,2120,2121],[2122,2124,2125],[2136,2138,2152],[2156,2168,2184],[2185,2186,2188],[2189,2200,2216],[2220,2232,2248],[2249,2250,2252],[2264,2312,2313],[2314,2316,2344],[2348,2376,2378],[2380,2408,2440],[2442,2444,2568],[2569,2572,2584],[2600,2632,2633],[2648,2664,2696],[2697,2700,2712],[2760,2776,2824],[2825,2828,2856],[2888,2952,2956]].flatten
lemma bmD:adI.all LO=true:=by
  simp only [adI,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adJ:List Nat:= [[3080,3081,3082],[3084,3096,3144],[3145,3146,3148],[3160,3336,3337],[3340,3400,3404],[4104,4105,4106],[4108,4109,4110],[4120,4124,4136],[4137,4138,4140],[4152,4156,4168],[4169,4170,4172],[4184,4200,4202],[4216,4232,4233],[4236,4296,4360],[4361,4362,4364],[4366,4376,4392],[4394,4396,4408],[4424,4426,4440],[4616,4617,4618],[4620,4632,4648]].flatten
lemma bmE:adJ.all LO=true:=by
  simp only [adJ,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adK:List Nat:= [[4649,4664,4872],[4873,4874,4876],[4888,4904,4920],[5128,5130,5132],[5384,5386,5388],[5640,5896,6152],[6153,6154,6156],[6157,6168,6184],[6185,6188,6200],[6216,6217,6218],[6220,6232,6248],[6264,6280,6281],[6284,6344,6408],[6409,6410,6412],[6440,6472,6474],[6664,6665,6680],[6920,6921,8200],[8201,8202,8203],[8204,8216,8220],[8232,8233,8234]].flatten
lemma bmF:adK.all LO=true:=by
  simp only [adK,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adL:List Nat:= [[8235,8236,8248],[8252,8264,8265],[8266,8280,8296],[8298,8312,8328],[8329,8330,8331],[8332,8344,8360],[8361,8362,8364],[8376,8392,8394],[8408,8456,8457],[8458,8460,8488],[8490,8492,8520],[8522,8552,8584],[8586,8588,8712],[8713,8714,8728],[8744,8745,8760],[8776,8808,8840],[8841,8842,8856],[8872,8888,8968],[8969,8970,9000],[9032,9096,9098]].flatten
lemma bmG:adL.all LO=true:=by
  simp only [adL,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adM:List Nat:= [[9224,9225,9226],[9227,9228,9240],[9256,9257,9258],[9260,9272,9288],[9289,9290,9304],[9320,9336,9352],[9353,9354,9384],[9480,9481,9482],[9484,9512,9516],[9544,9736,9737],[9752,9992,9993],[10248,10249,10250],[10252,10280,10281],[10284,10312,10313],[10314,10344,10376],[10377,10378,10380],[10408,10412,10440],[10442,10504,10536],[10568,10760,10761],[10792,10824,10888]].flatten
lemma bmH:adM.all LO=true:=by
  simp only [adM,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adN:List Nat:= [[11016,11272,11273],[11276,11336,11337],[12296,12297,12298],[12300,12312,12328],[12329,12330,12332],[12344,12552,12553],[12554,12584,12586],[14344,14345,14346],[14376,14377,16392],[16393,16394,16396],[16408,16409,16410],[16412,16424,16425],[16426,16428,16440],[16444,16456,16457],[16458,16460,16472],[16474,16488,16490],[16492,16504,16520],[16521,16536,16648],[16649,16650,16652],[16664,16680,16682]].flatten
lemma bmI:adN.all LO=true:=by
  simp only [adN,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def adO:List Nat:= [[16684,16712,16714],[16716,16776,16904],[16905,16906,16908],[16920,16921,16936],[16937,16940,16952],[16968,16969,16970],[16984,17000,17032],[17033,17048,17160],[17161,17162,17164],[17176,17192,17196],[17224,17226,17288],[17416,17418,17432],[17480,17482,17496],[18440,18441,18442],[18444,18456,18472],[18473,18476,18504],[18505,18506,18508],[18520,18536,18540],[18952,18953,18956],[19016,19017,19464]].flatten
lemma bmJ:adO.all LO=true:=by
  simp only [adO,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def ab3:List Nat:= [[19528,20488,20492],[20504,20520,20524],[20536,24584,24585],[24586,24588,24600],[24616,24617,24618],[24620,24632,24648],[24649,24650,24680],[24682,25096,25097],[25098,25128,25129],[28680,28712]].flatten
lemma b8d:ab3.all LO=true:=by
  simp only [ab3,Z9,ZA,Z8,ZB,Z5,Z4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def aCi:List Nat:=adD ++ adG ++ adH ++ adI ++ adJ ++ adK ++ adL ++ adM ++ adN ++ adO ++ ab3
lemma dwe:aCi.all LO=true:=by
  simp only [aCi,Z8,bmA,bmB,bmC,bmD,bmE,bmF,bmG,bmH,bmI,bmJ,b8d,Z6]
lemma coy :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=>u.testBit 3)=aCi:=XJ
lemma dX5 {u v:Nat} (hc:n8.testBit u=true)
    (hu:u.testBit 3=true) (hv:v∈K5 1880 0 4 u) :
    (u,v)∈(aQ4.flatMap fun r=>r.coeff.pairs)∨(u,v)∈cfa:=by
  have uh:u∈aCi:=by
    rw [← coy]
    exact List.mem_filter.mpr ⟨a5D hc,hu⟩
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dwe _ uh) _ hv
  simpa [cox,Zz2] using h
end aY
end
section
namespace Bq
open Finset Filter MeasureTheory dD bY eW eD
open d5 m9 mD f9 Rb
def Nw:List axA:= [
  ⟨656,0,5⟩,⟨657,4,5⟩,⟨662,5,1⟩,⟨692,4,1⟩,⟨920,0,2⟩,⟨920,2,3⟩,⟨1880,0,4⟩]
def ND:Prop:=
  ∀ a∈Nw, ∀ {ε: ℝ} {μ:Dist},Laws ε μ→iE μ jg→
    ∀ {s:Finset (Words 2)} {p:Profile 3},
      Entry (c7 μ 3) s a.diag a.third (· ∈jg) p→
      b9 s 0 1=a.root→False
def Selected (ε: ℝ) (m:Nat):Prop:=
  ∃ a∈Nw,a.root=m∧
    ∃ ν:Dist,Laws ε ν∧iE ν jg∧
      ∃ t:Finset (Words 2), ∃ p:Profile 3,b9 t 0 1=a.root∧
        Entry (c7 ν 3) t a.diag a.third (· ∈jg) p
private lemma eGi:abW 657 4 1 0:= ⟨by decide,by decide,by decide⟩
private lemma eGj:abW 662 5 0 2:= ⟨by decide,by decide,by decide⟩
private lemma eGk:abW 692 4 1 2:= ⟨by decide,by decide,by decide⟩
private lemma ap0 {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (hc:iE μ jg) {s:Finset (Words 2)} {a:axA}
    (ha:a∈Nw) (hm:b9 s 0 1=a.root)
    (live:c7 μ 2 {p | support p=s∧oR p< 1/6} ≠ 0)
    {c t:Col} (g:abW a.root a.diag c t):Selected ε a.root:=by
  obtain ⟨q,hq,hu⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae live
    (ae_restrict_of_ae (laws.uniform 2))
  change support q=s∧oR q< 1/6 at hq
  have hmask:e4 q=a.root:=by
    rw [← gC q,hq.1,hm]
  have hd : ![a.diag,a.diag]∈s:=
    hq.1 ▸ mem_support.mpr (QI hmask hu g)
  obtain ⟨p,entry⟩ :=bGT laws hc live a.diag a.third hd
  exact ⟨a,ha,rfl,μ,laws,hc,s,p,hm,entry⟩
private lemma bDT :
    ∀ a∈aBW,(a.root=656∨a.root=920∨a.root=1880)→
      a∈Nw:=by
  decide +kernel
private lemma ae3 {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (hc:iE μ jg) {s:Finset (Words 2)} {m:Nat}
    (hm:b9 s 0 1=m) (hr:m∈reps)
    (ho:m=656∨m=920∨m=1880)
    (live:c7 μ 2 {p | support p=s∧oR p< 1/6} ≠ 0)
    {d:Col} (hd : ![d,d]∈s):Selected ε m:=by
  obtain ⟨a,ha,e,t,p,har,ht,entry⟩ :=c4L laws hc hm hr live hd
  refine ⟨a,bDT a ha (har.symm ▸ ho),har,l6 e μ,?_,?_,t,p,ht,entry⟩
  · exact yZ laws e
  · exact Eb hc e
lemma ayS {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (hc:iE μ jg) {s:Finset (Words 2)} {m:Nat}
    (hm:b9 s 0 1=m) (hr:m∈reps)
    (live:c7 μ 2 {p | support p=s∧oR p< 1/6} ≠ 0)
    {d:Col} (hd : ![d,d]∈s):Selected ε m:=by
  simp only [reps,Zz0,ZC,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ae3 laws hc hm (by decide) (Or.inl rfl) live hd
  · exact ap0 laws hc (a:=⟨657,4,5⟩) (by decide) hm live eGi
  · exact ap0 laws hc (a:=⟨662,5,1⟩) (by decide) hm live eGj
  · exact ap0 laws hc (a:=⟨692,4,1⟩) (by decide) hm live eGk
  · exact ae3 laws hc hm (by decide) (Or.inr (Or.inl rfl)) live hd
  · exact ae3 laws hc hm (by decide) (Or.inr (Or.inr rfl)) live hd
lemma dJw {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (hc:iE μ jg)
    (positive:ND) {s:Finset (Words 2)} {m:Nat}
    (hm:b9 s 0 1=m) (hr:m∈reps)
    (live:c7 μ 2 {p | support p=s∧oR p< 1/6} ≠ 0)
    {d:Col} (hd : ![d,d]∈s):False:=by
  obtain ⟨a,ha,_,ν,hn,hc',t,p,ht,entry⟩ :=
    ayS laws hc hm hr live hd
  exact positive a ha hn hc' entry ht
end Bq
end
end
end
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 30000 in
section
section
namespace g4
open dD cP aY
def tO:List Data:= [KD,Aw,KG,Az,KI,KO,KQ,KR,AG,KV,pV,H7,I7,I8]
def cXG:List kF:= [
  ⟨(1104,4144),0,false,[0,1,2,3,4,5]⟩,
  ⟨(1105,4145),1,false,[0,1,2,3,4,5]⟩,
  ⟨(1105,4401),2,false,[0,1,2,3,4,5]⟩,
  ⟨(1106,4146),1,false,[0,2,1,4,3,5]⟩,
  ⟨(1106,6194),2,false,[0,2,1,4,3,5]⟩,
  ⟨(1108,4148),1,false,[0,3,4,1,2,5]⟩,
  ⟨(1108,12340),2,false,[0,3,4,1,2,5]⟩
]
lemma dxC:cXG.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXH:List kF:= [
  ⟨(1109,4147),3,false,[0,1,2,3,4,5]⟩,
  ⟨(1109,4156),3,false,[0,3,4,1,2,5]⟩,
  ⟨(1109,4402),4,false,[0,1,2,3,4,5]⟩,
  ⟨(1109,12344),4,false,[0,3,4,1,2,5]⟩,
  ⟨(1112,4152),1,false,[0,4,3,2,1,5]⟩,
  ⟨(1112,20536),2,false,[0,4,3,2,1,5]⟩,
  ⟨(1114,4147),3,false,[0,2,1,4,3,5]⟩
]
lemma dxD:cXH.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXI:List kF:= [
  ⟨(1114,4156),3,false,[0,4,3,2,1,5]⟩,
  ⟨(1114,6193),4,false,[0,2,1,4,3,5]⟩,
  ⟨(1114,20532),4,false,[0,4,3,2,1,5]⟩,
  ⟨(1360,4400),5,false,[0,1,2,3,4,5]⟩,
  ⟨(1360,4401),6,false,[0,1,2,3,4,5]⟩,
  ⟨(1361,4145),2,true,[0,1,3,2,4,5]⟩,
  ⟨(1361,4400),6,true,[0,1,3,2,4,5]⟩
]
lemma dxE:cXI.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXJ:List kF:= [
  ⟨(1361,4401),7,false,[0,1,2,3,4,5]⟩,
  ⟨(1362,4402),8,false,[0,1,2,3,4,5]⟩,
  ⟨(1364,4147),4,true,[0,1,3,2,4,5]⟩,
  ⟨(1364,4402),9,false,[0,1,2,3,4,5]⟩,
  ⟨(1364,4404),8,true,[0,1,3,2,4,5]⟩,
  ⟨(1364,20532),10,false,[0,1,2,3,4,5]⟩,
  ⟨(1364,28720),11,false,[0,1,2,3,4,5]⟩
]
lemma dxF:cXJ.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXK:List kF:= [
  ⟨(1368,20529),12,false,[0,1,2,3,4,5]⟩,
  ⟨(3152,6192),5,false,[0,2,1,4,3,5]⟩,
  ⟨(3152,6194),6,false,[0,2,1,4,3,5]⟩,
  ⟨(3153,6193),8,false,[0,2,1,4,3,5]⟩,
  ⟨(3154,4146),2,true,[0,3,1,4,2,5]⟩,
  ⟨(3154,6192),6,true,[0,3,1,4,2,5]⟩,
  ⟨(3154,6194),7,false,[0,2,1,4,3,5]⟩
]
lemma dxG:cXK.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXL:List kF:= [
  ⟨(3156,12338),12,false,[0,2,1,4,3,5]⟩,
  ⟨(3160,4147),4,true,[0,3,1,4,2,5]⟩,
  ⟨(3160,6193),9,false,[0,2,1,4,3,5]⟩,
  ⟨(3160,6200),8,true,[0,3,1,4,2,5]⟩,
  ⟨(3160,12344),10,false,[0,2,1,4,3,5]⟩,
  ⟨(3160,28720),11,false,[0,2,1,4,3,5]⟩,
  ⟨(4144,1104),0,false,[0,1,3,2,4,5]⟩
]
lemma dxH:cXL.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXM:List kF:= [
  ⟨(4145,1105),1,false,[0,1,3,2,4,5]⟩,
  ⟨(4145,1361),2,false,[0,1,3,2,4,5]⟩,
  ⟨(4146,1106),1,false,[0,3,1,4,2,5]⟩,
  ⟨(4146,3154),2,false,[0,3,1,4,2,5]⟩,
  ⟨(4147,1109),3,false,[0,1,3,2,4,5]⟩,
  ⟨(4147,1114),3,false,[0,3,1,4,2,5]⟩,
  ⟨(4147,1364),4,false,[0,1,3,2,4,5]⟩
]
lemma dxI:cXM.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXN:List kF:= [
  ⟨(4147,3160),4,false,[0,3,1,4,2,5]⟩,
  ⟨(4148,1108),1,false,[0,2,4,1,3,5]⟩,
  ⟨(4148,9300),2,false,[0,2,4,1,3,5]⟩,
  ⟨(4152,1112),1,false,[0,4,2,3,1,5]⟩,
  ⟨(4152,17496),2,false,[0,4,2,3,1,5]⟩,
  ⟨(4156,1109),3,false,[0,2,4,1,3,5]⟩,
  ⟨(4156,1114),3,false,[0,4,2,3,1,5]⟩
]
lemma dxJ:cXN.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXO:List kF:= [
  ⟨(4156,9297),4,false,[0,2,4,1,3,5]⟩,
  ⟨(4156,17490),4,false,[0,4,2,3,1,5]⟩,
  ⟨(4400,1360),5,false,[0,1,3,2,4,5]⟩,
  ⟨(4400,1361),6,false,[0,1,3,2,4,5]⟩,
  ⟨(4401,1105),2,true,[0,1,2,3,4,5]⟩,
  ⟨(4401,1360),6,true,[0,1,2,3,4,5]⟩,
  ⟨(4401,1361),7,false,[0,1,3,2,4,5]⟩
]
lemma dxK:cXO.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def cXP:List kF:= [
  ⟨(4402,1109),4,true,[0,1,2,3,4,5]⟩,
  ⟨(4402,1362),8,true,[0,1,2,3,4,5]⟩,
  ⟨(4402,1364),9,false,[0,1,3,2,4,5]⟩,
  ⟨(4402,17490),10,false,[0,1,3,2,4,5]⟩,
  ⟨(4402,19536),11,false,[0,1,3,2,4,5]⟩,
  ⟨(4404,1364),8,false,[0,1,3,2,4,5]⟩,
  ⟨(4408,17489),12,false,[0,1,3,2,4,5]⟩
]
lemma dxL:cXP.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coM:List kF:= [
  ⟨(6192,3152),5,false,[0,3,1,4,2,5]⟩,
  ⟨(6192,3154),6,false,[0,3,1,4,2,5]⟩,
  ⟨(6193,1114),4,true,[0,2,1,4,3,5]⟩,
  ⟨(6193,3153),8,true,[0,2,1,4,3,5]⟩,
  ⟨(6193,3160),9,false,[0,3,1,4,2,5]⟩,
  ⟨(6193,9297),10,false,[0,3,1,4,2,5]⟩,
  ⟨(6193,9552),11,false,[0,3,1,4,2,5]⟩
]
lemma d6G:coM.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coN:List kF:= [
  ⟨(6194,1106),2,true,[0,2,1,4,3,5]⟩,
  ⟨(6194,3152),6,true,[0,2,1,4,3,5]⟩,
  ⟨(6194,3154),7,false,[0,3,1,4,2,5]⟩,
  ⟨(6196,9298),12,false,[0,3,1,4,2,5]⟩,
  ⟨(6200,3160),8,false,[0,3,1,4,2,5]⟩,
  ⟨(6448,9297),11,true,[0,3,4,1,2,5]⟩,
  ⟨(6448,9552),13,false,[0,1,2,3,4,5]⟩
]
lemma d6H:coN.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coO:List kF:= [
  ⟨(6448,17490),11,true,[0,4,3,2,1,5]⟩,
  ⟨(6448,19536),13,false,[0,2,1,4,3,5]⟩,
  ⟨(9296,12336),5,false,[0,3,4,1,2,5]⟩,
  ⟨(9296,12340),6,false,[0,3,4,1,2,5]⟩,
  ⟨(9297,4156),4,true,[0,2,4,1,3,5]⟩,
  ⟨(9297,6193),10,false,[0,3,4,1,2,5]⟩,
  ⟨(9297,6448),11,false,[0,3,4,1,2,5]⟩
]
lemma d6I:coO.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coP:List kF:= [
  ⟨(9297,12337),8,true,[0,2,4,1,3,5]⟩,
  ⟨(9297,12344),9,false,[0,3,4,1,2,5]⟩,
  ⟨(9298,6196),12,false,[0,3,4,1,2,5]⟩,
  ⟨(9300,4148),2,true,[0,2,4,1,3,5]⟩,
  ⟨(9300,12336),6,true,[0,2,4,1,3,5]⟩,
  ⟨(9300,12340),7,false,[0,3,4,1,2,5]⟩,
  ⟨(9304,12344),8,false,[0,3,4,1,2,5]⟩
]
lemma d6J:coP.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coQ:List kF:= [
  ⟨(9552,6193),11,true,[0,3,1,4,2,5]⟩,
  ⟨(9552,6448),13,false,[0,1,3,2,4,5]⟩,
  ⟨(9552,20532),11,true,[0,4,2,3,1,5]⟩,
  ⟨(9552,28720),13,false,[0,2,4,1,3,5]⟩,
  ⟨(12336,9296),5,false,[0,2,4,1,3,5]⟩,
  ⟨(12336,9300),6,false,[0,2,4,1,3,5]⟩,
  ⟨(12337,9297),8,false,[0,2,4,1,3,5]⟩
]
lemma d6K:coQ.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coR:List kF:= [
  ⟨(12338,3156),12,false,[0,2,4,1,3,5]⟩,
  ⟨(12340,1108),2,true,[0,3,4,1,2,5]⟩,
  ⟨(12340,9296),6,true,[0,3,4,1,2,5]⟩,
  ⟨(12340,9300),7,false,[0,2,4,1,3,5]⟩,
  ⟨(12344,1109),4,true,[0,3,4,1,2,5]⟩,
  ⟨(12344,3160),10,false,[0,2,4,1,3,5]⟩,
  ⟨(12344,9297),9,false,[0,2,4,1,3,5]⟩
]
lemma d6L:coR.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coS:List kF:= [
  ⟨(12344,9304),8,true,[0,3,4,1,2,5]⟩,
  ⟨(12344,19536),11,false,[0,2,4,1,3,5]⟩,
  ⟨(17488,20528),5,false,[0,4,3,2,1,5]⟩,
  ⟨(17488,20536),6,false,[0,4,3,2,1,5]⟩,
  ⟨(17489,4408),12,false,[0,4,3,2,1,5]⟩,
  ⟨(17490,4156),4,true,[0,4,2,3,1,5]⟩,
  ⟨(17490,4402),10,false,[0,4,3,2,1,5]⟩
]
lemma d6M:coS.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coT:List kF:= [
  ⟨(17490,6448),11,false,[0,4,3,2,1,5]⟩,
  ⟨(17490,20530),8,true,[0,4,2,3,1,5]⟩,
  ⟨(17490,20532),9,false,[0,4,3,2,1,5]⟩,
  ⟨(17492,20532),8,false,[0,4,3,2,1,5]⟩,
  ⟨(17496,4152),2,true,[0,4,2,3,1,5]⟩,
  ⟨(17496,20528),6,true,[0,4,2,3,1,5]⟩,
  ⟨(17496,20536),7,false,[0,4,3,2,1,5]⟩
]
lemma d6N:coT.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coU:List kF:= [
  ⟨(19536,4402),11,true,[0,1,3,2,4,5]⟩,
  ⟨(19536,6448),13,false,[0,3,1,4,2,5]⟩,
  ⟨(19536,12344),11,true,[0,2,4,1,3,5]⟩,
  ⟨(19536,28720),13,false,[0,4,2,3,1,5]⟩,
  ⟨(20528,17488),5,false,[0,4,2,3,1,5]⟩,
  ⟨(20528,17496),6,false,[0,4,2,3,1,5]⟩,
  ⟨(20529,1368),12,false,[0,4,2,3,1,5]⟩
]
lemma d6O:coU.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coV:List kF:= [
  ⟨(20530,17490),8,false,[0,4,2,3,1,5]⟩,
  ⟨(20532,1114),4,true,[0,4,3,2,1,5]⟩,
  ⟨(20532,1364),10,false,[0,4,2,3,1,5]⟩,
  ⟨(20532,9552),11,false,[0,4,2,3,1,5]⟩,
  ⟨(20532,17490),9,false,[0,4,2,3,1,5]⟩,
  ⟨(20532,17492),8,true,[0,4,3,2,1,5]⟩,
  ⟨(20536,1112),2,true,[0,4,3,2,1,5]⟩
]
lemma d6P:coV.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def coW:List kF:= [
  ⟨(20536,17488),6,true,[0,4,3,2,1,5]⟩,
  ⟨(20536,17496),7,false,[0,4,2,3,1,5]⟩,
  ⟨(28720,1364),11,true,[0,1,2,3,4,5]⟩,
  ⟨(28720,3160),11,true,[0,2,1,4,3,5]⟩,
  ⟨(28720,9552),13,false,[0,3,4,1,2,5]⟩,
  ⟨(28720,19536),13,false,[0,4,3,2,1,5]⟩
]
lemma d6Q:coW.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  decide +kernel
def bvk:List kF:=cXG ++ cXH ++ cXI ++ cXJ ++ cXK ++ cXL ++ cXM ++ cXN ++ cXO ++ cXP ++ coM ++ coN ++ coO ++ coP ++ coQ ++ coR ++ coS ++ coT ++ coU ++ coV ++ coW
lemma dB8 :
    bvk.all (fun r=>decide (r.good 656 0 5 tO))=true:=by
  simp only [bvk,Z8,Z6,dxC,dxD,dxE,dxF,dxG,dxH,dxI,dxJ,dxK,dxL,d6G,d6H,d6I,d6J,d6K,d6L,d6M,d6N,d6O,d6P,d6Q]
lemma dPs :
    axt.all (fun p=>bvk.any (fun r=>r.outer == p))=true:=by
  decide +kernel
lemma bvf {a:Nat × Nat} (ha:a∈axt) :
    ∃ r:kF,r.outer=a∧r.good 656 0 5 tO:=by
  obtain ⟨r,hr,hp⟩ :=List.any_eq_true.mp (List.all_eq_true.mp dPs a ha)
  exact ⟨r,beq_iff_eq.mp hp,of_decide_eq_true (List.all_eq_true.mp dB8 r hr)⟩
end g4
end
section
namespace g4
open dD cP aY
def LG:List Data:= [KX,KY,oL,iG,L6,L7,kG,m7,f6,uj,Ie,Ih,sK]
def cXW:List kF:= [
  ⟨(258,912),0,false,[0,1,2,3,4,5]⟩,
  ⟨(258,913),1,false,[0,1,2,3,4,5]⟩,
  ⟨(258,914),2,false,[0,1,2,3,4,5]⟩,
  ⟨(258,916),3,false,[0,1,2,3,4,5]⟩,
  ⟨(258,17296),4,false,[0,1,2,3,4,5]⟩,
  ⟨(259,913),5,false,[0,1,2,3,4,5]⟩,
  ⟨(260,912),0,false,[0,1,3,2,4,5]⟩
]
lemma dxS:cXW.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cXX:List kF:= [
  ⟨(260,913),1,false,[0,1,3,2,4,5]⟩,
  ⟨(260,914),3,false,[0,1,3,2,4,5]⟩,
  ⟨(260,916),2,false,[0,1,3,2,4,5]⟩,
  ⟨(260,17296),4,false,[0,1,3,2,4,5]⟩,
  ⟨(261,913),5,false,[0,1,3,2,4,5]⟩,
  ⟨(262,912),6,false,[0,1,2,3,4,5]⟩,
  ⟨(262,913),7,false,[0,1,2,3,4,5]⟩
]
lemma dxT:cXX.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cXY:List kF:= [
  ⟨(262,914),8,false,[0,1,2,3,4,5]⟩,
  ⟨(262,916),8,false,[0,1,3,2,4,5]⟩,
  ⟨(262,17296),9,false,[0,1,2,3,4,5]⟩,
  ⟨(291,913),10,false,[0,1,2,3,4,5]⟩,
  ⟨(325,913),10,false,[0,1,3,2,4,5]⟩,
  ⟨(912,258),0,true,[0,1,2,3,4,5]⟩,
  ⟨(912,260),0,true,[0,1,3,2,4,5]⟩
]
lemma dxU:cXY.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cXZ:List kF:= [
  ⟨(912,262),6,true,[0,1,2,3,4,5]⟩,
  ⟨(913,258),1,true,[0,1,2,3,4,5]⟩,
  ⟨(913,259),5,true,[0,1,2,3,4,5]⟩,
  ⟨(913,260),1,true,[0,1,3,2,4,5]⟩,
  ⟨(913,261),5,true,[0,1,3,2,4,5]⟩,
  ⟨(913,262),7,true,[0,1,2,3,4,5]⟩,
  ⟨(913,291),10,true,[0,1,2,3,4,5]⟩
]
lemma dxV:cXZ.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cY0:List kF:= [
  ⟨(913,325),10,true,[0,1,3,2,4,5]⟩,
  ⟨(914,258),2,true,[0,1,2,3,4,5]⟩,
  ⟨(914,260),3,true,[0,1,3,2,4,5]⟩,
  ⟨(914,262),8,true,[0,1,2,3,4,5]⟩,
  ⟨(916,258),3,true,[0,1,2,3,4,5]⟩,
  ⟨(916,260),2,true,[0,1,3,2,4,5]⟩,
  ⟨(916,262),8,true,[0,1,3,2,4,5]⟩
]
lemma dxW:cY0.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cY1:List kF:= [
  ⟨(16642,17296),11,false,[0,1,2,3,4,5]⟩,
  ⟨(16644,17296),11,false,[0,1,3,2,4,5]⟩,
  ⟨(16646,17296),12,false,[0,1,2,3,4,5]⟩,
  ⟨(17296,258),4,true,[0,1,2,3,4,5]⟩,
  ⟨(17296,260),4,true,[0,1,3,2,4,5]⟩,
  ⟨(17296,262),9,true,[0,1,2,3,4,5]⟩,
  ⟨(17296,16642),11,true,[0,1,2,3,4,5]⟩
]
lemma dxX:cY1.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def cY2:List kF:= [
  ⟨(17296,16644),11,true,[0,1,3,2,4,5]⟩,
  ⟨(17296,16646),12,true,[0,1,2,3,4,5]⟩
]
lemma dxY:cY2.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  decide +kernel
def bvm:List kF:=cXW ++ cXX ++ cXY ++ cXZ ++ cY0 ++ cY1 ++ cY2
lemma dBa :
    bvm.all (fun r=>decide (r.good 662 5 1 LG))=true:=by
  simp only [bvm,Z8,Z6,dxS,dxT,dxU,dxV,dxW,dxX,dxY]
lemma dPu :
    axv.all (fun p=>bvm.any (fun r=>r.outer == p))=true:=by
  decide +kernel
lemma bvh {a:Nat × Nat} (ha:a∈axv) :
    ∃ r:kF,r.outer=a∧r.good 662 5 1 LG:=by
  obtain ⟨r,hr,hp⟩ :=List.any_eq_true.mp (List.all_eq_true.mp dPu a ha)
  exact ⟨r,beq_iff_eq.mp hp,of_decide_eq_true (List.all_eq_true.mp dBa r hr)⟩
end g4
end
section
namespace abX
open eD d5
lemma aUb {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (valid:iE μ Ck):iE μ jg:=by
  apply aMP laws valid
  intro ε' m hm ν laws' valid'
  have h:m=632:=by simpa [dropped] using hm
  subst m
  exact tB.cIR laws' valid'
end abX
end
section
namespace f7
open MeasureTheory eD bY dD d5
lemma dKW {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (valid:iE μ kC) :
    c7 μ 2 {p | e4 p=5905}= 0:=
  apK laws valid qu.e8l
    (fun _ h=>j8.contradiction h)
end f7
end
section
namespace g4
open dD cP aY
def Nk:List Data:= [AH,AO,AS,AY,B8,u6,B9,qH,u7,u9]
def cXQ:List kF:= [
  ⟨(17474,20532),0,false,[0,1,2,3,4,5]⟩,
  ⟨(17478,20532),1,false,[0,1,2,3,4,5]⟩,
  ⟨(17482,20532),2,false,[0,1,2,3,4,5]⟩,
  ⟨(17490,20516),0,true,[0,1,3,2,4,5]⟩,
  ⟨(17490,20518),1,true,[0,1,3,2,4,5]⟩,
  ⟨(17490,20524),2,true,[0,1,3,2,4,5]⟩,
  ⟨(17490,20532),3,false,[0,1,2,3,4,5]⟩
]
lemma dxM:cXQ.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def cXR:List kF:= [
  ⟨(17490,20774),4,false,[0,1,2,3,4,5]⟩,
  ⟨(17734,20532),4,true,[0,1,3,2,4,5]⟩,
  ⟨(18468,24770),5,false,[0,1,2,3,4,5]⟩,
  ⟨(18532,24770),6,false,[0,1,2,3,4,5]⟩,
  ⟨(18540,24770),7,false,[0,1,2,3,4,5]⟩,
  ⟨(18596,24642),5,true,[0,1,3,2,4,5]⟩,
  ⟨(18596,24674),6,true,[0,1,3,2,4,5]⟩
]
lemma dxN:cXR.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def cXS:List kF:= [
  ⟨(18596,24682),7,true,[0,1,3,2,4,5]⟩,
  ⟨(18596,24770),8,false,[0,1,2,3,4,5]⟩,
  ⟨(18596,24898),9,false,[0,1,2,3,4,5]⟩,
  ⟨(18724,24770),9,true,[0,1,3,2,4,5]⟩,
  ⟨(20516,17490),0,false,[0,1,3,2,4,5]⟩,
  ⟨(20518,17490),1,false,[0,1,3,2,4,5]⟩,
  ⟨(20524,17490),2,false,[0,1,3,2,4,5]⟩
]
lemma dxO:cXS.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def cXT:List kF:= [
  ⟨(20532,17474),0,true,[0,1,2,3,4,5]⟩,
  ⟨(20532,17478),1,true,[0,1,2,3,4,5]⟩,
  ⟨(20532,17482),2,true,[0,1,2,3,4,5]⟩,
  ⟨(20532,17490),3,false,[0,1,3,2,4,5]⟩,
  ⟨(20532,17734),4,false,[0,1,3,2,4,5]⟩,
  ⟨(20774,17490),4,true,[0,1,2,3,4,5]⟩,
  ⟨(24642,18596),5,false,[0,1,3,2,4,5]⟩
]
lemma dxP:cXT.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def cXU:List kF:= [
  ⟨(24674,18596),6,false,[0,1,3,2,4,5]⟩,
  ⟨(24682,18596),7,false,[0,1,3,2,4,5]⟩,
  ⟨(24770,18468),5,true,[0,1,2,3,4,5]⟩,
  ⟨(24770,18532),6,true,[0,1,2,3,4,5]⟩,
  ⟨(24770,18540),7,true,[0,1,2,3,4,5]⟩,
  ⟨(24770,18596),8,false,[0,1,3,2,4,5]⟩,
  ⟨(24770,18724),9,false,[0,1,3,2,4,5]⟩
]
lemma dxQ:cXU.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def cXV:List kF:= [
  ⟨(24898,18596),9,true,[0,1,2,3,4,5]⟩
]
lemma dxR:cXV.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  decide +kernel
def bvl:List kF:=cXQ ++ cXR ++ cXS ++ cXT ++ cXU ++ cXV
lemma dB9 :
    bvl.all (fun r=>decide (r.good 657 4 5 Nk))=true:=by
  simp only [bvl,Z8,Z6,dxM,dxN,dxO,dxP,dxQ,dxR]
lemma dPt :
    axu.all (fun p=>bvl.any (fun r=>r.outer == p))=true:=by
  decide +kernel
lemma bvg {a:Nat × Nat} (ha:a∈axu) :
    ∃ r:kF,r.outer=a∧r.good 657 4 5 Nk:=by
  obtain ⟨r,hr,hp⟩ :=List.any_eq_true.mp (List.all_eq_true.mp dPt a ha)
  exact ⟨r,beq_iff_eq.mp hp,of_decide_eq_true (List.all_eq_true.mp dB9 r hr)⟩
end g4
end
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num uW
namespace dL
def cVS (i j:C):Nat:=0
private lemma djQ :
    jX.primary.hall.all (fun g=>decide (Ao jX cVS (64*g.key)))=true:=by
  decide +kernel
lemma e9m {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=45}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=45:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,hu⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hs:b9 (support p) 0 1=45:=(gC p).trans hm
  have req:a3x jX.required (support p):=by
    exact axC.cfp hm hu
  exact hclass (Cd laws jX cVS dXI e9x
    (zD _ _ djQ) e9y 0 1
    bmT.1 bmT.2.1 bmT.2.2 (support p) hs req)
def cjr (i j:C):Nat:=match i.val,j.val with
  | 0,4=>15
  | 4,0=>16
  | _,_=>0
private lemma cZY :
    k8.primary.hall.all (fun g=>decide (Ao k8 cjr (64*g.key)))=true:=by
  decide +kernel
lemma dX8 {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=110}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=110:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,hu⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hs:b9 (support p) 0 1=110:=(gC p).trans hm
  have req:a3x k8.required (support p):=by
    simp [a3x,k8]
  exact hclass (Cd laws k8 cjr dLl dXB
    (zD _ _ cZY) dXT 0 2
    aTV.1 aTV.2.1 aTV.2.2 (support p) hs req)
def cjs (i j:C):Nat:=match i.val,j.val with
  | 0,4=>47
  | 0,5=>31
  | 1,2=>59
  | 1,3=>55
  | 2,1=>4
  | 3,1=>8
  | 4,0=>16
  | 5,0=>32
  | _,_=>0
private lemma cZZ :
    jt.primary.hall.all (fun g=>decide (Ao jt cjs (64*g.key)))=true:=by
  decide +kernel
lemma dX9 {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=121}= 0:=by
  by_contra hn
  have hf : ∃ᵐ p ∂(c7 μ 2),e4 p=121:=frequently_ae_iff.mpr hn
  obtain ⟨p,hm,hclass,hu⟩ :=
    (hf.and_eventually ((mC (c7 μ 2) support).and (laws.uniform 2))).exists
  have hs:b9 (support p) 0 1=121:=(gC p).trans hm
  have req:a3x jt.required (support p):=by
    simp [a3x,jt]
  exact hclass (Cd laws jt cjs dLm dXC
    (zD _ _ cZZ) dXU 0 1
    aTW.1 aTW.2.1 aTW.2.2 (support p) hs req)
end dL
end
section
open Filter Finset MeasureTheory bY eD dD eW
open d5 jG q9
namespace bF.Recursive
open bF.j9 (LZ aCz JG)
private lemma enF (ε: ℝ):dRA ε:=by
  intro μ s p m laws valid entry old normal
  obtain ⟨μ',laws',cap',s',q,entry',old',member,e,aligned⟩ :=
    JG laws valid entry old normal
  obtain ⟨seed,hseed,keyOld,left,right⟩ :=aCz member
  have hs:seed= ⟨m,b9 (support q) 0 2,b9 (support q) 1 2⟩ :=by
    cases seed
    simp_all
  subst seed
  exact ⟨μ',s',q,_,laws',cap',entry',old',rfl,rfl,hseed,e,aligned⟩
private lemma b2T {ε: ℝ} {μ:Dist} {remaining:List wW}
    (kept:Survives ε remaining) (laws:Laws ε μ) (valid:iE μ jg) :
    axj μ keyOf {k | aBS (remaining.map wW.key) k} :=
  dfW (Dx.b9I laws valid) (enF ε) kept laws valid
private lemma e6f (ε: ℝ):awy ε:=by
  intro stage μ kept laws valid
  exact ⟨valid,cG6 stage (b2T kept laws valid)⟩
lemma eop {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (valid:iE μ jg) :
    ∀ᵐ p ∂(c7 μ 3), ∀ k,keyOf (support p) k→False:=by
  filter_upwards [b2T (dR3 ε (e6f ε)) laws valid] with p empty k found
  obtain ⟨seed,member,_⟩ :=empty k found
  exact ZC member
end bF.Recursive
namespace Gp
lemma cNm {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (valid:iE μ jg) :
    ∀ᵐ p ∂(c7 μ 3), ∀ k,keyOf (support p) k→False:=
  bF.Recursive.eop laws valid
end Gp
end
section
open MeasureTheory eD bY dD d5 gQ
namespace Ej
private lemma enx:Coverage 659 jZ k6 gG a8N:=
  ⟨b9s,bwq,cSI,ekP⟩
private lemma evM:Nonneg 659 jZ:=dFj
private lemma ebE:a6a jZ:=aVk
private lemma eny:Coverage 693 n5 nY k9 a8O:=
  ⟨b9t,bwr,cSJ,ekQ⟩
private lemma evN:Nonneg 693 n5:=dFk
private lemma ebF:a6a n5:=aVl
private lemma enz:Coverage 922 lN n6 k4 a8P:=
  ⟨b9u,bwt,cSK,ekR⟩
private lemma evO:Nonneg 922 lN:=dFl
private lemma ebG:a6a lN:=aVm
lemma dwk {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    ∀ᵐ p ∂(c7 μ 2),e4 p=659→ ∀ q∈support p,q 0 ≠ q 1:=
  a0X laws enx evM ebE
lemma aTP {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=659}= 0:=
  Rb.aTP laws (dwk laws)
lemma dwl {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    ∀ᵐ p ∂(c7 μ 2),e4 p=693→ ∀ q∈support p,q 0 ≠ q 1:=
  a0X laws eny evN ebF
lemma aTQ {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=693}= 0:=
  Rb.aTQ laws (dwl laws)
lemma dwm {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    ∀ᵐ p ∂(c7 μ 2),e4 p=922→ ∀ q∈support p,q 0 ≠ q 1:=
  a0X laws enz evO ebG
lemma aTR {ε: ℝ} {μ:Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | e4 p=922}= 0:=
  Rb.aTR laws (dwm laws)
end Ej
end
section
namespace D5
open Filter MeasureTheory bY eD dD eW d5
lemma d6W {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (exclude : ∀ m∈failures,c7 μ 2 {p | ∃ f,Renames (e4 p) m f}= 0) :
    iE μ (m8 [5907,684,4060]):=by
  have avoid : ∀ᵐ p ∂(c7 μ 2),
      ∀ m: {m // m∈failures}, ¬ ∃ f,Renames (e4 p) m.val f:=by
    apply ae_all_iff.mpr
    intro m
    exact measure_eq_zero_iff_ae_notMem.mp (exclude m.val m.property)
  have first:=wT.cxp laws
  filter_upwards [first,avoid] with p hp ha
  obtain ⟨g,hg,seed,hs,f,hren⟩ :=hp
  have hs' :seed=15871:=by simpa only [List.mem_singleton] using hs
  subst seed
  let e:=qK hren
  let m:=e4 (j7 e 2 p)
  have rel:Renames (e4 p) m e:=qA e p
  have sub:kT m 15871:=
    Rd.aAy p hg (show Renames g.val 15871 e from hren)
  rcases cDg sub with ⟨n,hn,a,hfit⟩ | ⟨n,hn,a,hbad⟩
  · have step:dM.JX m n a:=hfit
    have bound:e4 p< 32768:=by
      rw [← gC]
      exact gJ _ _ _
    have bound' :n< 32768:=by
      simp only [caps,Zz0,ZC,or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    exact dM.aic bound bound' hn ((dM.Renames.into rel).trans step)
  · exact (ha ⟨n,hn⟩ ⟨_,dD.compose rel hbad⟩).elim
end D5
end
section
namespace aY
open gX.Cover gX.lO nD
def aTJ:List Nat:=apc ++ apd ++ apf ++ apg ++ aph ++ apj ++ apk ++ apl ++ apm ++ apn ++ aip ++ aiq ++ air ++ ais ++ ait ++ aiu ++ aiv
lemma dKO:aTJ.all DJ=true:=by
  simp only [aTJ,Z8,c3W,c3X,c3Y,c3Z,c40,c41,c42,c43,c44,c45,bAX,bAY,bAZ,bB0,bB1,bB2,bB3,Z6]
lemma c46:aTJ=aNa:=XJ
lemma e9d {u v:Nat} (hc:n8.testBit u=true) (ht:kN.testBit u=true)
    (hu:u.testBit 14=true) (hv:v∈JN 657 4 5 u) :
    (u,v)∈(axl.flatMap fun r=>r.coeff.pairs)∨(u,v)∈axu:=by
  have uh:u∈aTJ:=c46 ▸ bKy hc ht hu
  obtain ⟨hvt,hvc,hvk⟩ :=a5w hv
  have hvpool:v∈aNa:=bKy hvc hvt hvk
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKO _ uh) _ (aUT hv hvpool)
  have found:=dWj h
  simpa [cXv,Zz1] using found
end aY
end
section
namespace aY
open gX.Cover gX.lO nD
def aTI:List Nat:=ap2 ++ ap3 ++ ap4 ++ ap5 ++ ap6 ++ ap7 ++ ap8 ++ ap9 ++ apa ++ apb ++ aie ++ aif ++ aii ++ aij ++ aik ++ ail ++ aio
lemma dKN:aTI.all DH=true:=by
  simp only [aTI,Z8,c3L,c3M,c3N,c3O,c3P,c3Q,c3R,c3S,c3T,c3U,bAQ,bAR,bAS,bAT,bAU,bAV,bAW,Z6]
lemma c3V:aTI=aN9:=XJ
lemma e9c {u v:Nat} (hc:n8.testBit u=true) (ht:kN.testBit u=true)
    (hu:u.testBit 4=true) (hv:v∈JN 656 0 5 u) :
    (u,v)∈(ahY.flatMap fun r=>r.coeff.pairs)∨(u,v)∈axt:=by
  have uh:u∈aTI:=c3V ▸ bKx hc ht hu
  obtain ⟨hvt,hvc,hvk⟩ :=a5w hv
  have hvpool:v∈aN9:=bKx hvc hvt hvk
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKN _ uh) _ (aUT hv hvpool)
  have found:=dWi h
  simpa [cXu,Zz1] using found
end aY
end
section
namespace aY
open gX.Cover gX.lO nD
def aTK:List Nat:=apo ++ apq ++ apr ++ aps ++ apt ++ apu ++ apv ++ apw ++ apx ++ apy ++ aiw ++ aix ++ aiy ++ aiz ++ aiA ++ aiB ++ aiC
lemma dKP:aTK.all DK=true:=by
  simp only [aTK,Z8,c47,c48,c49,c4a,c4b,c4c,c4d,c4e,c4f,c4g,bB4,bB5,bB6,bB7,bB8,bB9,bBa,Z6]
lemma c4h:aTK=aNb:=XJ
lemma e9e {u v:Nat} (hc:n8.testBit u=true) (ht:kN.testBit u=true)
    (hu:u.testBit 8=true) (hv:v∈JN 662 5 1 u) :
    (u,v)∈(ahZ.flatMap fun r=>r.coeff.pairs)∨(u,v)∈axv:=by
  have uh:u∈aTK:=c4h ▸ bKz hc ht hu
  obtain ⟨hvt,hvc,hvk⟩ :=a5w hv
  have hvpool:v∈aNb:=bKz hvc hvt hvk
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKP _ uh) _ (aUT hv hvpool)
  have found:=dWk h
  simpa [cXw,Zz1] using found
end aY
end
section
namespace aY
open gX.Cover gX.lO nD
def aTM:List Nat:=apz ++ apA ++ apB ++ apC ++ apD ++ apF ++ apG ++ apH ++ apI ++ apJ ++ aiN ++ aiO ++ aiP ++ aiQ ++ aiR ++ aiS ++ aiT
lemma dKR:aTM.all DM=true:=by
  simp only [aTM,Z8,c4i,c4j,c4k,c4l,c4m,c4n,c4o,c4p,c4q,c4r,bBl,bBm,bBn,bBo,bBp,bBq,bBr,Z6]
lemma c4s:aTM=aNc:=XJ
lemma e9g {u v:Nat} (hc:n8.testBit u=true) (ht:kN.testBit u=true)
    (hu:u.testBit 1=true) (hv:v∈JN 920 0 2 u) :
    (u,v)∈(ai0.flatMap fun r=>r.coeff.pairs)∨(u,v)∈axw:=by
  have uh:u∈aTM:=c4s ▸ bKA hc ht hu
  obtain ⟨hvt,hvc,hvk⟩ :=a5w hv
  have hvpool:v∈aNc:=bKA hvc hvt hvk
  have h:=List.all_eq_true.mp (List.all_eq_true.mp dKR _ uh) _ (aUT hv hvpool)
  have found:=dWl h
  simpa [cXy,Zz1] using found
end aY
end
section
namespace bT.aj5
open MeasureTheory bY dD eD d6
private lemma numerical:aBR data where
  root_bound:=XJ
  witness_bound:=XJ
  positive:=erE
  all_actions:=dT4
  all_templates:=dFq
  all_inputs:=List.all_eq_true.mp dKF
  all_states:=fun u hu=>Bool.and_eq_true_iff.mp (List.all_eq_true.mp dR1 u hu)
  FU:=eA8
  a5Y:=eGE
  base:=XJ
private lemma compatible : ∀ i:Fin 15,
    data.compat i.val=dM.Num.je data.root i:=XJ
lemma excludes {ε: ℝ} {μ:d5.Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | ∃ f,Renames (e4 p) 103 f}= 0:=
  k3.aww.g6 data numerical compatible laws
end bT.aj5
end
section
namespace tP
open MeasureTheory bY eD dD d5 A9
lemma aMQ {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (valid:iE μ kC)
    (exclude : ∀ ε, ∀ m∈dropped, ∀ ν:Dist,Laws ε ν→iE ν kC→
      c7 ν 2 {p | e4 p=m}= 0) :
    iE μ Ck:=
  narrow (old:= [662,684,920,1884,5905]) (new:= [662,684,920,1880,632]) laws valid
    (by intro m hm; simp only [Zz0,ZC,or_false] at hm; omega) (by intro m hm; simp only [Zz0,ZC,or_false] at hm; omega)
    (by intro m hm; simp only [dropped,Zz0,ZC,or_false] at hm; omega)
    (exclude ε) facets removed dHX dpY complete
end tP
end
section
namespace xg
open Finset MeasureTheory Filter eD bY dD d5
open gQ gQ.Num
lemma d6D {ε: ℝ} {μ:Dist} (h:Laws ε μ) :
    ∀ᵐ p ∂(c7 μ 2),e4 p=1884→ ∀ q∈support p,q 0 ≠ q 1:=by
  exact aas h cD ckz d4c d4t
    d4v d4r
lemma dKU {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (h:iE μ kC) :
    c7 μ 2 {p | e4 p=1884}= 0:=by
  have he: {p:Profile 2 | e4 p=1884} =ᵐ[c7 μ 2]
      {p:Profile 2 | e4 p=1884∧ ∀ q∈support p,q 0 ≠ q 1}:=by
    filter_upwards [d6D laws] with p hp
    exact ⟨fun hm=> ⟨hm,hp hm⟩,And.left⟩
  exact (measure_congr he).trans (cgh.bmO laws h)
end xg
end
end
end
