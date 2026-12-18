import Conjectures.Erdos.P811V2.PaletteChecks2
import Conjectures.Erdos.P811V2.PaletteChecks1
import Conjectures.Erdos.P811V2.M32

section
open Bool renaming and_self → Z4
open List renaming mem_append → Z6, all_append → Z7, not_mem_nil → Z8, range → Z9, mem_cons → ZA, all_cons → ZB, all_nil → ZC
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
end
section
open cP
namespace bF.j9
open eD bY d5 eW
def dWo: List (Nat × Nat):= P8.net 13 15 13 0x8ca312848a303c49a5024e060554a462548226445560704558402308c50610c950a10aa462048457004549a4024
private lemma c2X
    {ε: ℝ} {μ: Dist} {s: Finset (bY.Words 2)} {p: Profile 3} {u v: Nat}
    (laws: Laws ε μ) (valid: iE μ jg)
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 656)
    (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v)
    (known: (u,v) ∈ ([(36,9426),(69,8888),(72,21041),(266,19077),(268,25219),(776,16897),(1109,12344),(1109,4402),(1352,21041),(1364,28720)]: List (Nat × Nat))): False:= by
  simp only [ZA,Z8,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aP6.jY bQc bQb b3x laws valid entry hm hu hv
  · exact aP7.jY bQe bQd b3y laws valid entry hm hu hv
  · exact aP8.jY bQg bQf b3z laws valid entry hm hu hv
  · exact aP9.jY bQi bQh b3A laws valid entry hm hu hv
  · exact aPa.jY bQk bQj b3B laws valid entry hm hu hv
  · exact aPb.jY bQm bQl b3C laws valid entry hm hu hv
  · exact aPc.jY bQo bQn b3D laws valid entry hm hu hv
  · exact aPd.jY bQq bQp b3E laws valid entry hm hu hv
  · exact aPe.lanesY 508 30 1 bQs bQr b3F laws valid entry hm hu hv
  · exact aPf.jY bQu bQt b3G laws valid entry hm hu hv
private lemma c2Y
    {ε: ℝ} {μ: Dist} {s: Finset (bY.Words 2)} {p: Profile 3} {u v: Nat}
    (laws: Laws ε μ) (valid: iE μ jg)
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 656)
    (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v)
    (known: (u,v) ∈ ([(4132,9426),(4156,9297),(4392,18001)]: List (Nat × Nat))): False:= by
  simp only [ZA,Z8,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPg.jY bQw bQv b3H laws valid entry hm hu hv
  · exact aPh.lanesY 448 12 1 bQy bQx b3I laws valid entry hm hu hv
  · exact aPi.lanesY 520 30 1 bQA bQz b3J laws valid entry hm hu hv
lemma e8I
    {ε: ℝ} {μ: Dist} {s: Finset (bY.Words 2)} {p: Profile 3} {u v: Nat}
    (laws: Laws ε μ) (valid: iE μ jg)
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 656)
    (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v)
    (known: (u,v) ∈ dWo): False:= by
  change (u,v) ∈ ([(36,9426),(69,8888),(72,21041),(266,19077),(268,25219),(776,16897),(1109,12344),(1109,4402),(1352,21041),(1364,28720)] ++ [(4132,9426),(4156,9297),(4392,18001)]: List (Nat × Nat)) at known
  simp only [Z6] at known
  rcases known with h0 | h1
  · exact c2X laws valid entry hm hu hv h0
  · exact c2Y laws valid entry hm hu hv h1
end bF.j9
end
section
open cP bY
namespace bF.j9.U38
set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
/-- The length is stored with the tape. Each decoded step is checked by Kj. -/
inductive T where
  | z (count u c:Nat)
  | b (count u p:Nat) (l r:T)
def go (b:j8.kD) (n w:Nat):T → Nat → Bool
  | .z count u c,s =>
    match j8.Kj b n w count u s with
    | none => false
    | some z => j8.aia b n [] z c
  | .b count u p l r,s =>
    match j8.Kj b n w count u s with
    | none => false
    | some z => go b n w l (j8.LD (p,true) z) && go b n w r (j8.LD (p,false) z)
lemma sound {v:Nat → Bool} {b:j8.kD} {n w:Nat}
    (hb:j8.dG v b n) (t:T) :
    ∀ s, rO v s → go b n w t s=true → False:=by
  induction t with
  | z count u c =>
    intro s hs h
    simp only [go] at h
    split at h
    · contradiction
    · rename_i z hz
      exact j8.ap1 hb [] z c (j8.uZ hb hs hz) h
  | b count u p l r il ir =>
    intro s hs h
    simp only [go] at h
    split at h
    · contradiction
    · rename_i z hz
      have good:=j8.uZ hb hs hz
      obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp h
      cases hp:v p with
      | false =>
        apply ir _ _ right
        rw [j8.a8E]
        exact wL (l:=(p,false)) hp good
      | true =>
        apply il _ _ left
        rw [j8.a8E]
        exact wL (l:=(p,true)) hp good
def ls:Array (Nat × Nat × Nat):=#[
(0,7,0xa1264468b0603562c132140588900c14080),
(81,7,0xdf93155a94a7c584d592f4888f952848280),
(195,8,0xa395938363534332302d2322201d131210030200),
(518,10,0x801ff581404f120400e0340c0280902007c180501002004000),
(1045,8,0x8e817e7d716e605e514e41403431302011100100),
(1189,8,0xb1a1817161504e41403e31302e21201e100e0100),
(1382,10,0xa762c801f0781c06c1a060170581404c120400f0300b028000),
(2053,8,0x817e6151504e41403e3d302e21201e11100e0100),
(2195,8,0xd3c3b39383736053504340333020131210030200),
(2566,10,0x8b61d835ff7f5605414044100340c02408e200601404004000),
(3139,9,0xa0ac960a2502492082401c8e062301046430110802000),
(3474,10,0xc4f01bcef1b86d1b0ec1aceb1a8ea1a4e91a0e819ce712c800),
(4277,10,0xe7b90e3b80dfb70dbb60d7b50d38521003e0c02e0801e04000),
(5205,12,0xbb0baea2f93f8ef7ef43f33f0a007006e06005e04003e02e02001e00e000),
(8211,11,0x805001f93f01c4380580a0104200380500800c81802204004808000),
(9251,10,0xd84d2308b2208721c06218052140400c830088200481000800),
(10243,10,0x904f23c0e0340c02c0a0208701805010030088200481000800),
(11076,11,0xa23386689af33e63cbf96f2be53c9f90f1fe3bc708df19e2fc28000),
(12387,11,0x861042003f27c4f49e13a2124240400720e01802804208008008000),
(13475,12,0xba0b92b90b82b80b608f16e14a13a11e10f1052050040030020012010000),
(16467,11,0x805001f83e27a4f41e13c0760280480800e01802905004004001000),
(17507,10,0xf43c2f03b2ec3a0b853124890208801c062180521404004000),
(18499,11,0x8a314218420824fc9f83e27a4f40a8901164288500620a010008000),
(19619,11,0x825042003f07c4f81d83a0720e01b93706c4d80280420800c011000),
(20691,10,0xf07c0ecbb0e0b80dc362d8352d4342d0330b04220801204000),
(21667,13,0xef0f3c6d435f1ad0bf85dc29e14509fc4f4205202801080600220100048020000),
(29764,14,0xc802e00b1424008d4230081420007c0185059015003c00e4035409501d005501400000),
(42644,18,0xb6a1c71a80fbc03af00c4002eb00ac002ab007c001eb0078001ab0059cc10f003ec00cf0030000bb0028000000),
(245639,20,0xbbe6096895870f58519081f607ff404be804790545c9545280451103ffe03ffc02b7d0164950fd8007cb5051900518000000),
(1053191,21,0xa8f4ad2ac027bb413ada09d6c04e72424aa2111e758871ac2ac0203d2b00a153d2e8100000753a0369d0189028ba70022c2a00000),
(2520919,20,0xd4480d0480c8490c847090690675005c1355a0e55779054790547704b8b52b8b52b0c5275001c1151acc514810147f000000),
(3416215,21,0xdaea86320c2f9ca17be50b10204cf9c2658e1256c082eb84081c1e7ce0f2c7062eb83081c184020397401aba80d5d001006000000),
(5261319,22,0x9dbf42739c091ab0243a008e8f82339c081ab0203a007a5381ab6c0616301777604e9e813778046de01038801cbf8072fd00ccf4000000),
(7854055,22,0xa8a482000007677c1d29206d8d81929205dd481530404f9c00f87203541c0d2a3034a480c17c02f9f00ba7b02e1c80a27a024a8c000000),
(10702087,21,0x979e84ad00213dc102ed07f72030c38180000871e037f8011c980864a0400001ee280ad000566800a2a00395001ca000240000000),
(12023767,15,17592186568704)]
def hint (i:Nat):a8T ahk:=
  let (a,w,v):=(ls[i/20]?).getD (0,1,0)
  let k:=a+P8.low w (v >>> (w * Nat.mod i 20))
  ((d7.jU .free [] 1 0 [k]:d7 ahk).hints[0]?).getD (.base (.baseColor 0 0))
def B:j8.kD:=.generated fun i => (hint i).clause
def L:QW:=⟨(Origin.mixed 0 1:Origin ahk).source,[],(List.range 703).map B.clause⟩
def A:=L.source.extra ++ L.rootLits
def pp (s n:Nat):=(List.range' s n).all fun i => (hint i).ok
lemma part {s n i:Nat} (h:pp s n=true) (lo:s ≤ i) (hi:i < s+n):(hint i).ok=true:=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
lemma p0:pp 0 96=true:=XJ
lemma p96:pp 96 96=true:=XJ
lemma p192:pp 192 96=true:=XJ
lemma p288:pp 288 96=true:=XJ
lemma p384:pp 384 96=true:=XJ
lemma p480:pp 480 96=true:=XJ
lemma p576:pp 576 96=true:=XJ
lemma p672:pp 672 31=true:=XJ
lemma ok (i:Nat) (hi:i < 703):(hint i).ok=true:=by
  by_cases h:i < 96
  · exact part p0 (by omega) h
  by_cases h:i < 192
  · exact part p96 (by omega) h
  by_cases h:i < 288
  · exact part p192 (by omega) h
  by_cases h:i < 384
  · exact part p288 (by omega) h
  by_cases h:i < 480
  · exact part p384 (by omega) h
  by_cases h:i < 576
  · exact part p480 (by omega) h
  by_cases h:i < 672
  · exact part p576 (by omega) h
  exact part p672 (by omega) hi
def s0:Nat:=j8.aTz A
def u0:Nat:=s0
def s1:Nat:=j8.LD (137,true) u0
def t1:T:=(.b 52 0x12744a0ec45130c12d8bf124b2264af09038018b40d48d771a47c1931c46e1ad03404ff1a06618ce8398e40cc2f0acfd3ecf90a025088e2380de829c18621685213 122 (.z 31 0x5364e93899a5d2d439240364c92c4a9304b928605805f11f465185c56f5ad1d46d168420970187 5) (.b 6 0x11a87e2809e330ca 124 (.z 26 0x14289b260952488f232b59e67421c8410c1e76964585604d5635895f4818881554 18) (.b 7 0x4762e4ad2aca941905 123 (.z 26 0x13b49b260952488f232a19e67421c8410c1e7c964585604d5635895f4821180d53 18) (.b 7 0x47327ca7298a33acea 115 (.z 26 0x1368d8358d4348d005e91a363e2f05613ca86957b521445096a51d465020e87a1a 18) (.b 4 1144641320133 119 (.z 26 0x1368d8358d4348d017691a36612f05613ca86497b521445096a51d46501858861b 18) (.b 4 1174775363783 76 (.z 25 0x40a09d467e1cd8beb9a3e2e48031004186418f62d8a63409554db95e5b5ed09 138) (.b 2 1237180 69 (.z 28 0x10102e6d1e274271a9a948ec7d120050603e729a26859e66d8d67041810ce9964f5a8ec 96) (.b 9 0x4da360d6350d234290a30a8 60 (.z 10 0x178de0779dd7861c8b6504d45c 14) (.b 1 1091 53 (.z 10 0x17edf97d5f47de1f8b25c48016 20) (.z 9 0x49b260952488f232769c81e 18))))))))))
lemma c1:go B 703 10 t1 s1=true:=XJ
def s2:Nat:=j8.LD (137,false) u0
def u2:Nat:=(j8.Kj B 703 10 8 0x11fc811b45f5795d52949 s2).getD 0
def s3:Nat:=j8.LD (133,true) u2
def t3:T:=(.b 42 0x1218ac2343b0b41e0dc932007c21c7a2f084288a8721d9761d67499964de765d92750d935cd54250834cd133cee3b2276c1847fdfd 118 (.z 45 0x4049cc60300be2c4ae0b9825f52a5c96e5b5805f1185bd6b7e9be6b610825c061ebda0e6f3308302c7b1f5e17dd5c5615756d5a55a2d8aa26 143) (.b 8 0x111c431585c1689a25c94 62 (.z 63 0x6ad04c792595c318c370832832074fe3375ce46fdaf2667d98e73a2818024c02f83c2c4ae0c403489216097f5f5324b12a5c96e5b528605805f11f465185c56f5ad1d46d168a610825c061dc9334cc 260) (.b 3 1210185865 39 (.z 6 0x12e60ba6e6475ce5 262) (.b 3 1257403545 148 (.z 71 0x4a11bc6c9fa6d0e04f661ba5011486d5c32413258325493e49c6919c640982343d02400fa5e175515434ce78962369a246aeaaea9ebca0a6e2a89f2141000c902c5695a15b5695647d194616b4751b458f63d0f27f9f379600 18) (.b 5 0x5ae6ada7699bb 102 (.z 21 0x4852a8200d95b568eb3a81f30d1d46d1684a11839868f1ac4f46e 593) (.b 2 1111116 141 (.z 22 0x141102400fe3eab0aa0490e0356a59a66196651ba2448e22e0c45228 18) (.b 33 0x4a53dcf53ccf03bd775d974505314bd294791c45e9ca56a4a8ab8a066a920bd2e4881ed7a5e55c56157 38 (.b 14 0x1054060cc2b3f4250894450a0280621714c7 90 (.z 3 1721304490 179) (.z 5 0x57852ebb9ec40 18)) (.z 37 0x42183e5e9152a0114212e210024c320c40640da10dc0e8112d81301c3f041ef7a9b668d9f6458cada7f99e430287d 34))))))))
lemma c3:go B 703 10 t3 s3=true:=XJ
def s4:Nat:=j8.LD (133,false) u2
def u4:Nat:=(j8.Kj B 703 10 9 0x4591d444119515394d4e537 s4).getD 0
def s5:Nat:=j8.LD (129,true) u4
def t5:T:=(.b 41 0x4892d8bf134431289d1f0871e8bb2f084288a8725ee7b5e9799ac695eb6a5a475cd935cd54250834cd133cee3b2298360644d12 132 (.z 42 0x13f0e123c340c02c0a42608c1b05ea9a5e7592a448e84c1a87e125d6749b96e1b56c9ae6adb72809e3286618ce839a25855f3701b1 18) (.b 8 0x12d439605805f11f46518 131 (.z 42 0x13a4e726c983f0e3384df2488f230340c02c0a42608c1b05e9e9eaa9a5e7592a448e8491a87e131a7699b72809e328711ade561d86 18) (.b 10 0x10c436040035c56f5ad1d46d16 144 (.z 40 0x10002137cc4231bc65696a16429ce7c8fcb9050c01203e2b8412c4be5e979609324b12a5b96d4c12e4a0f64350b4511144115 75) (.b 8 0x10905366998659946e9b3 73 (.z 54 0x1418dc6201301d9771dc409e8b22893029675996506c9b25492a963d9de732ccb0214b7300be0f8b12b8415a56856d5a6097f5f5324b12a5c96e5b52e7fa10826476eca0 25) (.b 13 0x43b0dc300a41b05e408ca4a9123a1886a 71 (.b 21 0x53c4ee521c0771584f1d05b5214451d46500b487a1a9363548c1f 103 (.z 17 0x47232e6da2499234663a0e6388de75222881886f4ab 18) (.z 30 0x174c4ba80219825f308a42dd07a0239accc0270b12b840130497f1f6791df6bda8ad29f98878 0)) (.z 43 0x47232e6da2499234663a0e6388de88a204f13b6f6520b8771584f1d0605214451d46500b40121e869e8755c36741dab29aa1e5500418 18))))))
lemma c5:go B 703 10 t5 s5=true:=XJ
def s6:Nat:=j8.LD (129,false) u4
def t6:T:=(.b 11 0x47814476194730815053d4c48921 132 (.z 42 0x10700001df176cfa3104e009755652d46aaba66aaa1a538c2bea4e7092c701587416c621a9d6749b96e1b56c9b72809e896157cdc0 66) (.b 8 0x12d439605805f11f46518 141 (.z 55 0x427a388a0fc3c040030297f4c92c4a96e4c128475167b1c66818e8420961eb2a225a8e0a014c0810c701581e13da975d976e85c1689a25c94068162448e22e0c625148aa28 212) (.b 7 0x4b92217a5e55c56157 140 (.z 51 0x42ea48600fc3c04003011324b1304b9285c51d46d167559d8420961e999509e16c0810c701581e13dac6ed9979c5c1689a25c94068162448e22e127f9cb89a24 216) (.b 8 0x127c851e5695a15b56956 135 (.z 67 0x4f26799c785835cd0e430f13c0ef4a517802042ea2d160551500f032afa76b7a8e6b925b751894966371e887304770204f018621a87e73dee745ce731b96e1b56c9946cca0278cc3282f0acfd3ee2b85d1082608 87) (.b 7 0x49c5c96e5b5304b928 128 (.z 23 0x45803c0c1485000a568d24e88cc02b8b12f9fb774f43c90d42e1d864dd 87) (.b 4 1122368787748 122 (.z 14 0x16097f5f5324b12a5c56f5ad1d46d1684187 87) (.b 6 0x12087e2809e330ca 105 (.z 12 0x1268972448b6ddb38b62c80115784f4 8) (.b 0 1 94 (.z 12 0x1268972448b6ddb38b62c801157dd0d 8) (.b 0 1 88 (.z 7 0x5635895f87eb17d57e 122) (.b 1 1214 112 (.z 7 0x5635895f87eb17ed83 122) (.b 2 1236160 134 (.z 15 0x45803c0c1485000a568d24e88cb12b9e07761c 87) (.z 19 0x5705b1334b52b03c0c00a989b2313e07c10d64585604d534 87))))))))))))
lemma c6:go B 703 10 t6 s6=true:=XJ
def t4:T:=.b 9 0x4591d444119515394d4e537 129 t5 t6
lemma c4:go B 703 10 t4 s4=true:=by
  change (go B 703 10 t5 s5 && go B 703 10 t6 s6)=true
  exact Bool.and_eq_true_iff.mpr ⟨c5,c6⟩
def t2:T:=.b 8 0x11fc811b45f5795d52949 133 t3 t4
lemma c2:go B 703 10 t2 s2=true:=by
  change (go B 703 10 t3 s3 && go B 703 10 t4 s4)=true
  exact Bool.and_eq_true_iff.mpr ⟨c3,c4⟩
def t0:T:=.b 0 1 137 t1 t2
lemma c0:go B 703 10 t0 s0=true:=by
  change (go B 703 10 t1 s1 && go B 703 10 t2 s2)=true
  exact Bool.and_eq_true_iff.mpr ⟨c1,c2⟩
lemma refutes:aBT L:=by
  intro v base ass
  have g:j8.dG v B 703:=by
    intro i hi
    exact base _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  apply sound g t0 s0 _ c0
  change rO v (j8.aTz A)
  rw [j8.c37]
  exact qv _ ass
open nI Finset MeasureTheory eD dD d5 jG eW in
lemma models {ε:ℝ} {μ:Dist} {S:Finset (bY.Words 3)}
    (laws:Laws ε μ) (valid:iE μ jg)
    (live:c7 μ 3 {p | support p=S} ≠ 0) (shape:Shape ahk S):Models (mJ ahk S) L:=by
  have tags:ajm ahk L:=by
    intro l hl
    change l ∈ ([]:List Lit) at hl
    exact (List.not_mem_nil hl).elim
  apply djH laws valid live tags 0 1 rfl XJ (by decide)
  intro p ext acc clause hc
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hc
  exact dDH shape ext acc _ (ok i (List.mem_range.mp hi))
open nI Finset MeasureTheory eD dD d5 jG eW in
lemma excludes {ε:ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:iE μ jg) (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=ahk.m) (hu:b9 (support p) 0 2=ahk.u)
    (hv:b9 (support p) 1 2=ahk.v):False:=by
  have shape:=inside b4h entry hm hu hv
  obtain ⟨l,hl,_⟩:=l9 refutes (models laws valid entry.live shape)
  change l ∈ ([]:List Lit) at hl
  exact List.not_mem_nil hl
end
end
end bF.j9.U38
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c34
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(1364,4144),(1364,4146),(1364,4402),(3140,12466),(3148,12466),(3284,8232)]:List (Nat × Nat))):False:=by
  simp only [ZA,Z8,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aPN.jY bRA bRz b4e laws valid entry hm hu hv
  · exact aPO.lanesY 492 21 1 bRC bRB b4f laws valid entry hm hu hv
  · exact aPP.lanesY 520 16 1 bRE bRD b4g laws valid entry hm hu hv
  · exact U38.excludes laws valid entry hm hu hv
  · exact aPR.lanesY 560 25 13 bRI bRH b4i laws valid entry hm hu hv
  · exact aPS.jY bRK bRJ b4j laws valid entry hm hu hv
end bF.j9
end
section
open cP
namespace bF.j9
open eD bY d5 eW
def dWp: List (Nat × Nat):= P8.net 13 15 46 0x8883338808b338808333888832b0808b2b080832b06054cd46254cd44056cd44054cd44050cd46164c4c6164c442264554206455420605542066554e0605542264455625445522464552244455607045520604552066455226445462544542246454224445462544506070450e06045026704452560445616444522644446164444272440526144052724404226440426704014570045452404547140054714004
lemma e8J
    {ε: ℝ} {μ: Dist} {s: Finset (bY.Words 2)} {p: Profile 3} {u v: Nat}
    (laws: Laws ε μ) (valid: iE μ jg)
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 920)
    (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v)
    (known: (u,v) ∈ dWp): False:= by
  let packet0: List (Nat × Nat):= [(4,9098),(5,9098),(69,8850),(69,8888),(1025,4920),(1028,4402)]
  let packet1: List (Nat × Nat):= [(1028,5010),(1029,4874),(1029,5010),(1092,12466),(1092,4402),(1093,12466)]
  let packet2: List (Nat × Nat):= [(1093,4784),(1093,4920),(1104,28720),(1104,12344),(1104,12586),(1108,4386)]
  let packet3: List (Nat × Nat):= [(1108,4387),(1108,12586),(1108,4402),(1109,4147),(1109,4144),(1109,12344)]
  let packet4: List (Nat × Nat):= [(1109,4386),(1109,4387),(1109,12586),(1109,4402),(1364,28720),(1364,4147)]
  let packet5: List (Nat × Nat):= [(1364,4144),(1364,4146),(1364,4402),(3140,12466),(3148,12466),(3284,8232)]
  let packet6: List (Nat × Nat):= [(3284,8234),(3284,8235),(3284,12586),(3284,12330),(4784,16449),(4784,16453)]
  let packet7: List (Nat × Nat):= [(4784,17473),(4920,16449),(4920,16453),(4920,17473)]
  change (u,v) ∈ (packet0 ++ (packet1 ++ (packet2 ++ (packet3 ++ (packet4 ++ (packet5 ++ (packet6 ++ packet7))))))) at known
  rcases (Z6 (s:= packet0)).mp known with hit | known
  · exact c2Z laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet1)).mp known with hit | known
  · exact c30 laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet2)).mp known with hit | known
  · exact c31 laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet3)).mp known with hit | known
  · exact c32 laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet4)).mp known with hit | known
  · exact c33 laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet5)).mp known with hit | known
  · exact c34 laws valid entry hm hu hv hit
  rcases (Z6 (s:= packet6)).mp known with hit | known
  · exact c35 laws valid entry hm hu hv hit
  exact c36 laws valid entry hm hu hv known
end bF.j9
end
section
namespace aY
open bF
abbrev N7: qd:= ⟨⟨1112,28680,[[0,0,0],[0,0,4],[0,4,0],[0,4,4],[0,4,5],[0,5,4],[0,5,5],[1,1,1],[1,3,3],[1,5,3],[2,2,2],[2,3,4],[2,4,4],[3,1,1],[3,3,3],[4,0,0],[4,0,4],[4,2,2],[4,4,0],[4,4,4],[5,0,0],[5,5,5]],1880⟩,1,1,
  (.join 55 (.join 27 (.join 13 (.join 6 (.join 3 (.join 1 (.value [23,37]) (.join 2 (.value [21]) (.value [27,37]))) (.join 4 (.value [50,343]) (.join 5 (.value [60,311]) (.value [60,341])))) (.join 9 (.join 7 (.value [60,385]) (.join 8 (.value [62,391]) (.value [74,373]))) (.join 11 (.join 10 (.value [86,391]) (.value [98,393])) (.join 12 (.value [110,391]) (.value [122,393]))))) (.join 20 (.join 16 (.join 14 (.value [130,371]) (.join 15 (.value [134,381]) (.value [140,387]))) (.join 18 (.join 17 (.value [142,375]) (.value [146,389])) (.join 19 (.value [152,367]) (.value [20,155,157,159,161,163,165])))) (.join 23 (.join 21 (.value [154,349]) (.join 22 (.value [156,357]) (.value [156,383]))) (.join 25 (.join 24 (.value [158,389]) (.value [160,367])) (.join 26 (.value [162,369]) (.value [164,397])))))) (.join 41 (.join 34 (.join 30 (.join 28 (.value [22,167,169,171,173,175,177]) (.join 29 (.value [166,343]) (.value [172,329]))) (.join 32 (.join 31 (.value [174,391]) (.value [176,393])) (.join 33 (.value [178,377]) (.value [188,367])))) (.join 37 (.join 35 (.value [26,191,193,195,197,199,201]) (.join 36 (.value [190,377]) (.value [194,391]))) (.join 39 (.join 38 (.value [196,329]) (.value [200,369])) (.join 40 (.value [202,315]) (.value [206,329]))))) (.join 48 (.join 44 (.join 42 (.value [212,337]) (.join 43 (.value [214,315]) (.value [218,329]))) (.join 46 (.join 45 (.value [224,367]) (.value [230,343])) (.join 47 (.value [236,339]) (.value [238,317])))) (.join 51 (.join 49 (.value [242,391]) (.join 50 (.value [248,339]) (.value [36,251,253,255,257,259,261]))) (.join 53 (.join 52 (.value [250,343]) (.value [252,381])) (.join 54 (.value [254,331]) (.value [256,389]))))))) (.join 82 (.join 68 (.join 61 (.join 58 (.join 56 (.value [258,391]) (.join 57 (.value [260,339]) (.value [262,317]))) (.join 59 (.value [266,373]) (.join 60 (.value [272,369]) (.value [278,391])))) (.join 64 (.join 62 (.value [284,369]) (.join 63 (.value [290,343]) (.value [302,393]))) (.join 66 (.join 65 (.value [370,380,382,384]) (.value [374,380,382,384])) (.join 67 (.value [376,380,382,384]) (.value [380,382,384,386]))))) (.join 75 (.join 71 (.join 69 (.value [310,366]) (.join 70 (.value [310,368]) (.value [314,356]))) (.join 73 (.join 72 (.value [316,356]) (.value [330,348])) (.join 74 (.value [336,340]) (.value [338,340])))) (.join 78 (.join 76 (.value [310,396]) (.join 77 (.value [328,384]) (.value [340,388]))) (.join 80 (.join 79 (.value [340,390]) (.value [340,392])) (.join 81 (.value [342,384]) (.value [348,380])))))) (.join 96 (.join 89 (.join 85 (.join 83 (.value [356,372]) (.join 84 (.value [154,168]) (.value [154,170]))) (.join 87 (.join 86 (.value [156,198]) (.value [156,226])) (.join 88 (.value [156,254]) (.value [156,274])))) (.join 92 (.join 90 (.value [60,403]) (.join 91 (.value [404,51,63,75,87,99,111,123]) (.value [412,131,143,155]))) (.join 94 (.join 93 (.value [416,135,147,159]) (.value [422,141,153,165])) (.join 95 (.value [424,167,179,191]) (.value [190,425]))))) (.join 103 (.join 99 (.join 97 (.value [192,427]) (.join 98 (.value [434,177,189,201]) (.value [436,203,215]))) (.join 101 (.join 100 (.value [440,207,219]) (.value [446,213,225])) (.join 102 (.value [448,227,239,251,263,275]) (.value [452,231,243,255,267,279])))) (.join 106 (.join 104 (.value [458,237,249,261,273,285]) (.join 105 (.value [464,291,303]) (.value [413,423,425,435,437,447,449,459,402]))) (.join 108 (.join 107 (.value [405,417,441,453,465,424]) (.value [405,417,441,453,465,426])) (.join 109 (.value [156,416]) (.value [156])))))))),108,[
    e9 [311,4,341,5,385,6,403,89,357,21,383,22,226,86,274,88,366,68,368,69,396,75,336,73,338,74,388,77,392,79,342,80,314,70,316,71,152,18,188,33,224,44,200,38,272,59,284,61,164,26,212,41,236,46,248,49,260,56,146,17,158,23,176,31,166,28,250,51,202,39,214,42,238,47,262,57,434,97,446,100,458,103,135,92,448,101,436,98,381,14,370,64,374,65,376,66,386,67,348,81,130,13,142,16,178,32,190,35,140,15,154,20,412,91,424,94,422,93] 105,
    e9 [311,4,341,5,385,6,403,89,357,21,383,22,198,85,226,86,254,87,274,88,416,108,366,68,368,69,396,75,336,73,338,74,388,77,390,78,392,79,328,76,342,80,314,70,316,71,372,82,152,18,188,33,224,44,200,38,272,59,284,61,164,26,212,41,236,46,248,49,260,56,256,54,62,7,86,9,110,11,194,36,242,48,258,55,278,60,98,10,122,12,176,31,302,63,196,37,206,40,218,43,50,3,230,45,250,51,290,62,202,39,214,42,238,47,262,57,74,8,266,58,434,97,446,100,458,103,404,90,452,102,464,104,440,99,448,101,436,98,424,106,426,107,190,95,192,96,26,34,37,2,253,50,381,52,370,64,374,65,386,67,348,81,130,13,142,16,140,15,154,20,412,91,422,93] 105
  ],e9 [21,1,156,109,311,4,341,5,385,6,366,68,368,69,396,75,338,74,388,77,390,78,392,79,328,76,342,80,160,24,162,25,164,26,260,56,158,23,256,54,174,30,258,55,176,31,172,29,166,28,250,51,155,19,349,20,168,83,170,84,330,72,380,81,22,27,254,53,252,52,37,0] 50⟩
lemma cxA: N7.check=true:= XJ
abbrev DG: qd:= ⟨⟨1114,43,[[0,0,0],[0,0,2],[0,0,4],[0,4,0],[0,4,4],[0,5,5],[1,1,1],[1,3,3],[2,2,0],[2,2,2],[2,4,0],[2,4,4],[3,1,1],[3,2,1],[3,3,3],[4,0,0],[4,0,2],[4,0,4],[4,2,0],[4,2,2],[4,4,0],[4,4,4],[5,0,0],[5,1,0],[5,5,5]],1880⟩,2,2,
  (.join 98 (.join 49 (.join 24 (.join 12 (.join 6 (.join 3 (.join 1 (.value [5,21,35,41]) (.join 2 (.value [13,47]) (.value [17,27]))) (.join 4 (.value [49]) (.join 5 (.value [29]) (.value [60,389])))) (.join 9 (.join 7 (.value [62,361]) (.join 8 (.value [4,65,67,69,71,73,75]) (.value [70,357]))) (.join 10 (.value [72,359]) (.join 11 (.value [74,361]) (.value [80,355]))))) (.join 18 (.join 15 (.join 13 (.value [80,385]) (.join 14 (.value [80,433]) (.value [86,441]))) (.join 16 (.value [96,419]) (.join 17 (.value [98,411]) (.value [110,411])))) (.join 21 (.join 19 (.value [12,113,115,117,119,121,123]) (.join 20 (.value [116,435]) (.value [118,409]))) (.join 22 (.value [120,411]) (.join 23 (.value [122,361]) (.value [124,383])))))) (.join 36 (.join 30 (.join 27 (.join 25 (.value [128,393]) (.join 26 (.value [130,365]) (.value [132,367]))) (.join 28 (.value [132,427]) (.join 29 (.value [134,369]) (.value [16,137,139,141,143,145,147])))) (.join 33 (.join 31 (.value [138,425]) (.join 32 (.value [142,365]) (.value [144,407]))) (.join 34 (.value [146,409]) (.join 35 (.value [150,393]) (.value [156,419]))))) (.join 42 (.join 39 (.join 37 (.value [158,375]) (.join 38 (.value [20,161,163,165,167,169,171]) (.value [166,401]))) (.join 40 (.value [168,373]) (.join 41 (.value [170,435]) (.value [174,413])))) (.join 45 (.join 43 (.value [180,419]) (.join 44 (.value [182,411]) (.value [186,427]))) (.join 47 (.join 46 (.value [194,411]) (.value [26,197,199,201,203,205,207])) (.join 48 (.value [198,365]) (.value [200,393]))))))) (.join 73 (.join 61 (.join 55 (.join 52 (.join 50 (.value [202,425]) (.join 51 (.value [204,377]) (.value [206,379]))) (.join 53 (.value [206,399]) (.join 54 (.value [206,429]) (.value [28,209,211,213,215,217,219])))) (.join 58 (.join 56 (.value [208,413]) (.join 57 (.value [210,365]) (.value [212,423]))) (.join 59 (.value [214,401]) (.join 60 (.value [214,425]) (.value [216,377]))))) (.join 67 (.join 64 (.join 62 (.value [218,379]) (.join 63 (.value [218,405]) (.value [222,365]))) (.join 65 (.value [228,407]) (.join 66 (.value [230,409]) (.value [234,383])))) (.join 70 (.join 68 (.value [238,377]) (.join 69 (.value [240,389]) (.value [242,381]))) (.join 71 (.value [34,245,247,249,251,253,255]) (.join 72 (.value [244,359]) (.value [246,383])))))) (.join 85 (.join 79 (.join 76 (.join 74 (.value [248,373]) (.join 75 (.value [250,377]) (.value [252,389]))) (.join 77 (.value [254,381]) (.join 78 (.value [258,383]) (.value [262,377])))) (.join 82 (.join 80 (.value [266,381]) (.join 81 (.value [270,393]) (.value [274,377]))) (.join 83 (.value [276,419]) (.join 84 (.value [278,381]) (.value [40,281,283,285,287,289,291]))))) (.join 91 (.join 88 (.join 86 (.value [280,359]) (.join 87 (.value [282,393]) (.value [284,373]))) (.join 89 (.value [286,377]) (.join 90 (.value [288,403]) (.value [290,381])))) (.join 94 (.join 92 (.value [294,413]) (.join 93 (.value [298,407]) (.value [300,419]))) (.join 96 (.join 95 (.value [302,411]) (.value [310,407])) (.join 97 (.value [314,411]) (.value [46,317,319,321,323,325,327])))))))) (.join 147 (.join 122 (.join 110 (.join 104 (.join 101 (.join 99 (.value [316,361]) (.join 100 (.value [318,383]) (.value [320,375]))) (.join 102 (.value [322,379]) (.join 103 (.value [322,387]) (.value [324,381])))) (.join 107 (.join 105 (.value [326,391]) (.join 106 (.value [48,329,331,333,335,337,339]) (.value [328,361]))) (.join 108 (.value [332,375]) (.join 109 (.value [334,379]) (.value [334,395]))))) (.join 116 (.join 113 (.join 111 (.value [334,417]) (.join 112 (.value [336,381]) (.value [346,409]))) (.join 114 (.value [348,411]) (.join 115 (.value [384,386,388,394]) (.value [390,394,398,404])))) (.join 119 (.join 117 (.value [384,398,402,404]) (.join 118 (.value [354,406]) (.value [354,410]))) (.join 120 (.value [358,404]) (.join 121 (.value [366,390]) (.value [372,394])))))) (.join 134 (.join 128 (.join 125 (.join 123 (.value [374,388]) (.join 124 (.value [376,384]) (.value [378,382]))) (.join 126 (.value [378,392]) (.join 127 (.value [380,384]) (.value [354,440])))) (.join 131 (.join 129 (.value [356,428]) (.join 130 (.value [360,432]) (.value [364,432]))) (.join 132 (.value [368,416]) (.join 133 (.value [374,418]) (.value [374,424]))))) (.join 140 (.join 137 (.join 135 (.value [378,412]) (.join 136 (.value [378,422]) (.value [378,426]))) (.join 138 (.value [394,434]) (.join 139 (.value [400,428]) (.value [404,424])))) (.join 143 (.join 141 (.value [408,432]) (.join 142 (.value [64,334]) (.value [66,334]))) (.join 145 (.join 144 (.value [68,334]) (.value [72,332])) (.join 146 (.value [80,136]) (.value [80,196]))))))) (.join 171 (.join 159 (.join 153 (.join 150 (.join 148 (.value [80,330]) (.join 149 (.value [80,338]) (.value [84,332]))) (.join 151 (.value [108,332]) (.join 152 (.value [112,218]) (.value [140,334])))) (.join 156 (.join 154 (.value [160,334]) (.join 155 (.value [162,334]) (.value [164,334]))) (.join 157 (.value [168,332]) (.join 158 (.value [192,332]) (.value [208,350]))))) (.join 165 (.join 162 (.join 160 (.value [220,332]) (.join 161 (.value [226,332]) (.value [264,332]))) (.join 163 (.value [288,332]) (.join 164 (.value [306,334]) (.value [312,332])))) (.join 168 (.join 166 (.value [61,73,85,97,109,121,133,145,157,169,181,193,205,217,229,241,253,265,277,289,301,313,325,337,349]) (.join 167 (.value [114,445]) (.value [80,447]))) (.join 169 (.value [452,63,75,87,99,111,123]) (.join 170 (.value [454,125,137]) (.value [458,129,141])))))) (.join 183 (.join 177 (.join 174 (.join 172 (.value [460,131,143]) (.join 173 (.value [462,133,145]) (.value [464,135,147]))) (.join 175 (.value [468,151,163,175,187]) (.join 176 (.value [476,159,171,183,195]) (.value [478,197,209,221])))) (.join 180 (.join 178 (.value [480,199,211,223]) (.join 179 (.value [484,203,215,227]) (.value [486,205,217,229]))) (.join 181 (.value [488,207,219,231]) (.join 182 (.value [492,235,247,259,271,283,295,307]) (.value [496,239,251,263,275,287,299,311]))))) (.join 189 (.join 186 (.join 184 (.value [498,241,253,265,277,289,301,313]) (.join 185 (.value [500,243,255,267,279,291,303,315]) (.value [508,323,335,347]))) (.join 187 (.value [334,509]) (.join 188 (.value [510,325,337,349]) (.value [512,327,339,351])))) (.join 192 (.join 190 (.value [455,459,461,463,465,444]) (.join 191 (.value [479,481,485,487,489,446]) (.value [485,487,489,497,499,501,509,511,513,446]))) (.join 194 (.join 193 (.value [445,453,469,477,481,489,493,501,508]) (.value [332])) (.join 195 (.value [333,424]) (.value [333]))))))))),193,[
    e9 [355,11,385,12,433,13,196,146,338,148,447,167,375,107,72,144,84,149,108,150,168,156,192,157,220,159,226,160,264,161,288,162,312,164,406,117,410,118,376,123,380,126,364,130,408,140,388,122,418,132,424,133,144,32,228,64,298,92,310,95,120,21,302,94,314,96,348,113,204,50,216,60,238,67,250,74,262,78,274,81,286,88,242,69,254,76,266,79,278,83,290,90,324,103,336,111,198,47,210,56,222,63,230,65,346,112,60,5,240,68,252,75,96,15,156,35,180,42,276,82,300,93,202,49,214,59,133,165,486,179,496,182,500,184,510,187,480,177,498,183,484,178,367,26,427,27,390,120,378,136,326,104,206,51,218,61,322,101,334,108,488,180,508,185,479,190,513,191,209,176,351,188] 158,
    e9 [49,3,29,4,355,11,385,12,433,13,136,145,330,147,338,148,374,133,404,139,406,117,410,118,440,127,376,123,380,126,360,129,364,130,408,140,158,36,218,62,144,32,98,16,110,17,182,43,194,45,302,94,314,96,86,14,216,60,242,69,254,76,266,79,278,83,290,90,336,111,62,6,74,10,122,22,328,106,130,25,142,31,198,47,210,56,222,63,146,33,230,65,452,168,500,184,335,105,460,171,480,177,379,108,395,109,417,110,140,152,162,154,306,163,509,186,382,124,392,125,412,134,422,135,426,136,434,137,368,131,124,23,234,66,246,72,258,77,128,24,150,34,270,80,282,86,174,41,208,55,294,91,212,57,132,27,186,44,170,40,134,28,454,169,492,181,458,170,468,174,215,54,462,172,476,175,464,173,444,189,489,192,401,58,207,180,428,138] 53,
    e9 [49,3,29,4,355,11,385,12,433,13,136,145,196,146,330,147,338,148,424,194,406,117,410,118,376,123,380,126,360,129,364,130,408,140,138,30,202,49,214,59,144,32,120,21,204,50,216,60,250,74,286,88,254,76,290,90,324,103,336,111,74,10,122,22,316,98,328,106,130,25,142,31,198,47,210,56,118,20,146,33,335,105,460,171,379,108,395,109,417,110,64,141,66,142,68,143,140,152,160,153,162,154,164,155,382,124,392,125,412,134,422,135,426,136,372,121,434,137,368,131,16,29,124,23,246,72,318,99,128,24,200,48,282,86,208,55,212,57,132,27,168,39,248,73,284,87,116,19,170,40,134,28,27,2,454,169,458,170,207,46,219,54,462,172,464,173,444,189,399,52,429,53,405,62,112,151,114,166,390,115,402,116,356,128,400,138,358,119,12,18,326,104,288,89,70,8,166,38,72,9,244,71,280,85,47,1,40,84,4,7,20,37,35,0,253,70,389,75,386,114,374,122,322,102,320,100] 97
  ],e9 [332,193] 195⟩
lemma cxB: DG.check=true:= XJ
abbrev Jy: qd:= ⟨⟨1144,43,[[0,0,0],[0,0,4],[0,4,0],[0,4,4],[0,5,5],[1,1,1],[1,1,2],[1,3,3],[2,2,1],[2,2,2],[2,4,4],[3,1,1],[3,2,1],[3,3,3],[4,0,0],[4,0,2],[4,0,4],[4,2,0],[4,2,2],[4,4,0],[4,4,4],[5,0,0],[5,1,0],[5,5,5]],1880⟩,1,2,
  (.join 73 (.join 36 (.join 18 (.join 9 (.join 4 (.join 2 (.join 1 (.value [47]) (.value [27])) (.join 3 (.value [60,347]) (.value [66,341]))) (.join 6 (.join 5 (.value [66,371]) (.value [66,419])) (.join 7 (.value [72,427]) (.join 8 (.value [84,397]) (.value [96,397]))))) (.join 13 (.join 11 (.join 10 (.value [108,347]) (.value [110,369])) (.join 12 (.value [114,379]) (.value [120,355]))) (.join 15 (.join 14 (.value [122,369]) (.value [126,379])) (.join 16 (.value [132,421]) (.join 17 (.value [144,395]) (.value [146,399])))))) (.join 27 (.join 22 (.join 20 (.join 19 (.value [156,361]) (.value [168,421])) (.join 21 (.value [170,405]) (.value [176,393]))) (.join 24 (.join 23 (.value [180,397]) (.value [188,381])) (.join 25 (.value [190,363]) (.join 26 (.value [192,415]) (.value [26,195,197,199,201,203,205]))))) (.join 31 (.join 29 (.join 28 (.value [194,399]) (.value [196,351])) (.join 30 (.value [198,409]) (.value [200,387]))) (.join 33 (.join 32 (.value [200,411]) (.value [202,363])) (.join 34 (.value [204,391]) (.join 35 (.value [214,393]) (.value [216,395]))))))) (.join 54 (.join 45 (.join 40 (.join 38 (.join 37 (.value [218,345]) (.value [222,359])) (.join 39 (.value [224,363]) (.value [226,375]))) (.join 42 (.join 41 (.value [228,367]) (.value [230,345])) (.join 43 (.value [234,359]) (.join 44 (.value [236,363]) (.value [238,375]))))) (.join 49 (.join 47 (.join 46 (.value [240,367]) (.value [246,359])) (.join 48 (.value [248,363]) (.value [252,367]))) (.join 51 (.join 50 (.value [254,345]) (.value [258,359])) (.join 52 (.value [260,363]) (.join 53 (.value [262,405]) (.value [264,367])))))) (.join 63 (.join 58 (.join 56 (.join 55 (.value [266,345]) (.value [270,359])) (.join 57 (.value [272,363]) (.value [276,367]))) (.join 60 (.join 59 (.value [278,345]) (.value [282,359])) (.join 61 (.value [284,393]) (.join 62 (.value [286,405]) (.value [288,397]))))) (.join 68 (.join 65 (.join 64 (.value [294,359]) (.value [296,393])) (.join 66 (.value [300,397]) (.join 67 (.value [308,365]) (.value [310,367])))) (.join 70 (.join 69 (.value [46,315,317,319,321,323,325]) (.value [314,347])) (.join 71 (.value [318,361]) (.join 72 (.value [318,379]) (.value [320,365])))))))) (.join 109 (.join 91 (.join 82 (.join 77 (.join 75 (.join 74 (.value [320,381]) (.value [320,403])) (.join 76 (.value [322,367]) (.value [332,395]))) (.join 79 (.join 78 (.value [334,397]) (.value [340,392])) (.join 80 (.value [340,396]) (.join 81 (.value [344,390]) (.value [358,380]))))) (.join 86 (.join 84 (.join 83 (.value [360,374]) (.value [360,380])) (.join 85 (.value [362,370]) (.value [364,368]))) (.join 88 (.join 87 (.value [364,378]) (.value [366,370])) (.join 89 (.value [340,426]) (.join 90 (.value [346,418]) (.value [350,418])))))) (.join 100 (.join 95 (.join 93 (.join 92 (.value [354,402]) (.value [360,404])) (.join 94 (.value [360,410]) (.value [364,398]))) (.join 97 (.join 96 (.value [364,404]) (.value [364,408])) (.join 98 (.value [380,420]) (.join 99 (.value [386,414]) (.value [394,418]))))) (.join 104 (.join 102 (.join 101 (.value [66,134]) (.value [66,316])) (.join 103 (.value [66,324]) (.value [138,320]))) (.join 106 (.join 105 (.value [150,320]) (.value [152,318])) (.join 107 (.value [154,318]) (.join 108 (.value [158,320]) (.value [162,320]))))))) (.join 127 (.join 118 (.join 113 (.join 111 (.join 110 (.value [164,318]) (.value [166,318])) (.join 112 (.value [174,204]) (.value [178,318]))) (.join 115 (.join 114 (.value [212,318]) (.value [242,320])) (.join 116 (.value [250,318]) (.join 117 (.value [274,318]) (.value [290,320]))))) (.join 122 (.join 120 (.join 119 (.value [298,318]) (.value [66,433])) (.join 121 (.value [438,61,73,85,97,109]) (.value [440,111,123,135]))) (.join 124 (.join 123 (.value [444,115,127,139]) (.value [450,121,133,145])) (.join 125 (.value [452,147,159,171]) (.join 126 (.value [456,151,163,175]) (.value [458,153,165,177])))))) (.join 136 (.join 131 (.join 129 (.join 128 (.value [460,155,167,179]) (.value [462,157,169,181])) (.join 130 (.value [470,189,201,213]) (.value [472,191,203,215]))) (.join 133 (.join 132 (.value [474,193,205,217]) (.value [476,219,231,243,255,267,279,291])) (.join 134 (.value [480,223,235,247,259,271,283,295]) (.join 135 (.value [482,225,237,249,261,273,285,297]) (.value [484,227,239,251,263,275,287,299]))))) (.join 141 (.join 138 (.join 137 (.value [486,229,241,253,265,277,289,301]) (.value [494,309,321,333])) (.join 139 (.value [320,495]) (.join 140 (.value [496,311,323,335]) (.value [441,445,451,453,457,463,477,481,487,494])))) (.join 143 (.join 142 (.value [459,461,471,473,483,485,495,497,432]) (.value [439,451,463,475,487,494])) (.join 144 (.value [318]) (.join 145 (.value [319,414]) (.value [319]))))))))),143,[
    e9 [341,3,371,4,419,5,433,119,361,70,379,71,152,105,154,106,164,109,166,110,178,112,212,113,250,115,274,116,298,118,392,78,396,79,362,84,366,87,394,99,374,82,380,83,404,92,410,93,364,86,460,127,176,21,214,34,284,60,296,64,334,77,190,24,202,32,224,38,236,43,248,47,260,51,272,56,310,67,322,75,332,76,226,39,238,44,188,23,320,73,262,52,286,61,200,31,308,66,458,126,472,130,482,134,496,139,494,137,484,135,470,129] 141,
    e9 [47,0,27,1,341,3,371,4,419,5,134,100,316,101,324,102,386,98,396,79,362,84,366,87,346,89,350,90,394,99,200,30,180,22,288,62,300,65,202,32,228,40,240,45,252,48,264,53,276,57,322,75,314,69,196,28,144,16,486,136,321,68,365,72,381,73,403,74,138,103,150,104,158,107,162,108,242,114,290,117,495,138,368,85,378,86,398,94,404,95,408,96,358,81,360,83,420,97,354,91,110,10,122,13,114,11,126,14,146,17,194,27,170,20,198,29,222,37,234,42,246,46,258,50,270,55,282,59,294,63,156,18,132,15,168,19,120,12,440,121,444,122,452,124,205,26,480,133,462,128,450,123,391,33,174,111,344,80,456,125,218,36,230,41,254,49,266,54,278,58,477,140] 132,
    e9 [47,0,341,3,371,4,419,5,134,100,316,101,324,102,414,144,396,79,426,88,366,87,346,89,394,99,192,25,84,7,96,8,180,22,288,62,300,65,72,6,228,40,240,45,252,48,264,53,276,57,322,75,60,2,108,9,314,69,144,16,216,35,438,120,486,136,321,68,365,72,381,73,403,74,138,103,150,104,158,107,162,108,242,114,290,117,495,138,368,85,378,86,398,94,404,95,358,81,360,83,420,97,354,91,110,10,122,13,114,11,126,14,146,17,170,20,222,37,234,42,246,46,258,50,270,55,282,59,294,63,156,18,132,15,168,19,120,12,440,121,444,122,452,124,480,133,462,128,450,123,475,142,205,131,391,33,174,111,344,80,456,125,218,36,230,41,254,49,266,54,278,58,477,140] 132
  ],e9 [318,143] 145⟩
lemma cxC: Jy.check=true:= XJ
abbrev a3e: qd:= ⟨⟨9304,28680,[[0,0,0],[0,0,4],[0,4,0],[0,4,4],[0,4,5],[0,5,4],[0,5,5],[1,1,1],[1,3,3],[1,5,3],[2,2,2],[2,3,4],[2,4,4],[3,1,1],[3,3,3],[3,3,5],[4,0,0],[4,0,4],[4,2,2],[4,4,0],[4,4,4],[5,0,0],[5,5,3],[5,5,5]],1880⟩,1,1,
  (.join 26 (.join 13 (.join 6 (.join 3 (.join 1 (.value [21]) (.join 2 (.value [25]) (.value [27,39]))) (.join 4 (.value [64,339]) (.join 5 (.value [64,369]) (.value [64,413])))) (.join 9 (.join 7 (.value [20,159,161,163,165,167,169]) (.join 8 (.value [158,377]) (.value [160,385]))) (.join 11 (.join 10 (.value [160,411]) (.value [162,417])) (.join 12 (.value [164,395]) (.value [166,397]))))) (.join 19 (.join 16 (.join 14 (.value [168,425]) (.join 15 (.value [24,183,185,187,189,191,193]) (.value [182,341]))) (.join 17 (.value [184,381]) (.join 18 (.value [186,419]) (.value [188,357])))) (.join 22 (.join 20 (.value [190,359]) (.join 21 (.value [192,395]) (.value [26,195,197,199,201,203,205]))) (.join 24 (.join 23 (.value [194,341]) (.value [196,383])) (.join 25 (.value [198,419]) (.value [200,357])))))) (.join 39 (.join 32 (.join 29 (.join 27 (.value [202,359]) (.join 28 (.value [204,397]) (.value [38,267,269,271,273,275,277]))) (.join 30 (.value [266,345]) (.join 31 (.value [266,371]) (.value [268,379])))) (.join 35 (.join 33 (.value [270,359]) (.join 34 (.value [272,417]) (.value [274,419]))) (.join 37 (.join 36 (.value [276,367]) (.value [368,370,376,380])) (.join 38 (.value [368,376,378,380]) (.value [368,376,380,382]))))) (.join 46 (.join 42 (.join 40 (.value [368,378,380,384]) (.join 41 (.value [368,380,382,384]) (.value [338,394]))) (.join 44 (.join 43 (.value [338,396]) (.value [344,384])) (.join 45 (.value [358,376]) (.value [366,368])))) (.join 49 (.join 47 (.value [338,418]) (.join 48 (.value [338,424]) (.value [340,412]))) (.join 51 (.join 50 (.value [356,412]) (.value [358,410])) (.join 52 (.value [368,416]) (.value [160]))))))),52,[
    e9 [25,1,339,3,369,4,413,5,385,8,411,9,394,41,396,42,418,46,366,45,416,51,340,48,356,49,344,43,358,50,192,20,204,27,186,17,198,24,274,34,276,35,272,33,182,15,194,22,188,18,200,25,266,29,190,19,202,26,270,32,185,14,381,16,378,39,382,40,268,31,196,23,38,28,26,21] 2
  ],e9 [21,0,25,1,160,52,339,3,369,4,413,5,394,41,396,42,418,46,424,47,366,45,416,51,340,48,356,49,164,11,192,20,166,12,204,27,186,17,198,24,274,34,168,13,276,35,162,10,272,33,182,15,194,22,188,18,200,25,159,6,377,7,358,44,190,19,202,26,270,32,185,14,381,16,370,36,378,37,382,38,266,30,268,31,196,23,38,28,26,21] 2⟩
lemma cxD: a3e.check=true:= XJ
end aY
end
section
open Filter Finset MeasureTheory bY eD dD eW
open d5 jG q9
namespace bF.Recursive
def wW.key (s: wW): Key:= ⟨⟨s.old,tZ,false⟩,s.u,s.v⟩
def Survives (ε: ℝ) (remaining: List wW): Prop :=
  ∀ {μ: Dist} {s: Finset (Words 2)} {p: Profile 3} {m u v: Nat},
    Laws ε μ→ iE μ jg→ gT (c7 μ 3) s tZ false p →
      b9 s 0 1= m→ b9 (support p) 0 2= u→ b9 (support p) 1 2= v →
      (⟨m,u,v⟩ : wW) ∈ a83→ (⟨m,u,v⟩ : wW) ∈ remaining
def dRA (ε: ℝ): Prop :=
  ∀ {μ: Dist} {s: Finset (Words 2)} {p: Profile 3} {m: Nat},
    Laws ε μ→ iE μ jg→ gT (c7 μ 3) s tZ false p →
    b9 s 0 1= m→ (m= 656∨ m= 920) →
    ∃ (μ' : Dist) (s' : Finset (Words 2)) (q: Profile 3) (seed: wW),
      Laws ε μ' ∧ iE μ' jg∧ gT (c7 μ' 3) s' tZ false q ∧
      b9 s' 0 1= seed.old∧ b9 (support q) 0 2= seed.u ∧
      b9 (support q) 1 2= seed.v∧ seed ∈ a83 ∧
      ∃ e: Equiv.Perm Col,
        Aligned e (wW.key ⟨m,b9 (support p) 0 2,b9 (support p) 1 2⟩)
          (wW.key seed)
lemma dfW {ε: ℝ} {μ: Dist} {remaining: List wW}
    (pairClass : ∀ᵐ p ∂(c7 μ 2),mD.F7 p →
      ∃ m ∈ [656,920], ∃ f,Renames (e4 p) m f)
    (first: dRA ε) (kept: Survives ε remaining) (laws: Laws ε μ) (valid: iE μ jg) :
    axj μ keyOf {k | aBS (remaining.map wW.key) k}:= by
  have projected : ∀ᵐ p ∂(c7 μ 3),mD.F7 (project 2 p) →
      ∃ m ∈ [656,920], ∃ f,Renames (e4 (project 2 p)) m f:= by
    have mapped : ∀ᵐ p ∂Measure.map (project 2) (c7 μ 3),
        mD.F7 p → ∃ m ∈ [656,920], ∃ f,Renames (e4 p) m f:= by
      rwa [laws.marginal 2]
    exact ae_of_ae_map (qo 2).aemeasurable mapped
  filter_upwards [projected,mC (c7 μ 3) support] with p norm live
  intro k root
  have nd: mD.F7 (project 2 p):= by
    intro w hw same
    obtain ⟨c,hc⟩ := (r9 p w).mp hw
    exact root.2.2.2.2.1 ⟨Fin.snoc w c,hc,same⟩
  obtain ⟨m,hm,f,rename⟩ := norm nd
  have normal: m= 656∨ m= 920:= by simpa using hm
  have oldMask: b9 (support p) 0 1= e4 (project 2 p) :=
    aAw.trans (gC _)
  have exactRename: Renames k.head.old m f:= (oldMask.symm.trans root.1) ▸ rename
  obtain ⟨μ₀,q₀,laws₀,cap₀,entry₀,old₀,e₀,align₀⟩ :=
    dVd laws valid root live exactRename normal
  obtain ⟨μ₁,s₁,q₁,seed,laws₁,cap₁,entry₁,old,left,right,member,e₁,align₁⟩ :=
    first laws₀ cap₀ entry₀ old₀ normal
  have survives: seed ∈ remaining:= by
    cases seed
    exact kept laws₁ cap₁ entry₁ old left right member
  exact ⟨wW.key seed,List.mem_map.mpr ⟨_,survives,rfl⟩,_,
    dT6 (bEh align₀ align₁)⟩
end bF.Recursive
end
section
open Finset MeasureTheory
open dD bY eW gX jE
namespace tB
private lemma dhF :
    aAE.all (fun p=> decide (p.1.1< p.1.2 ∧
      p.2.1.1< p.2.1.2∧ p.2.2.1< p.2.2.2))=true:= XJ
private lemma eCE {ν: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT ν s tK true p)
    {u v: Nat} (hm: b9 s 0 1= 632)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (tr: Eo) (htr: tr ∈ aAE) (hn: (endpoints tr).Nodup)
    (hM: adjacent 632 tr.1.1 tr.1.2=true)
    (hU: adjacent u tr.2.1.1 tr.2.1.2=true)
    (hV: adjacent v tr.2.2.1 tr.2.2.2=true): False:= by
  rcases tr with ⟨⟨m₁,m₂⟩,⟨⟨u₁,u₂⟩,⟨v₁,v₂⟩⟩⟩
  have ord:= of_decide_eq_true (List.all_eq_true.mp dhF _ htr)
  apply Md h.triangle ord.2.1 ord.2.2 ord.1
    (hu.symm ▸ hU) (hv.symm ▸ hV) ((h.pairMask01.symm.trans hm).symm ▸ hM)
  simp only [endpoints,List.nodup_cons,ZA,Z8,or_false,
    not_or,and_true] at hn
  simp only [Finset.disjoint_left,colors,Finset.mem_insert,Finset.mem_singleton]
  aesop
lemma d2F {ν: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (entry: gT ν s tK true p)
    {u v: Nat} (hm: b9 s 0 1= 632)
    (hu: b9 (support p) 0 2= u) (hv: b9 (support p) 1 2= v)
    (vcap: nT.jS v=true): v ∈ eligible u:= by
  have hbase {q: Words 3} (hq: q ∈ support p): q8 q ∈ Aa :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (abR q),dSV entry hm hu hv hq⟩
  have hreal {q: Words 3} (hq: q ∈ support p): realized u v (q8 q) :=
    b9H (aGX entry hm hu hv hq)
  have hcolors (a: Nat) (ha: a< 3) (c: Nat) (hc: c< 6) :
      ∃ q ∈ Aa,coord q a= c∧ realized u v q:= by
    let i: Fin 3:= ⟨a,ha⟩
    let j: Col:= ⟨c,hc⟩
    have hpos: 0< mass p (fun q=> decide (q i= j)):= by
      rw [entry.uniform]
      norm_num
    obtain ⟨q,hq,he⟩ := (Yb p _).mp hpos
    have hc' : coord (q8 q) i.val= (q i).val:= C9 q i
    rw [of_decide_eq_true he] at hc'
    exact ⟨q8 q,hbase hq,hc',hreal hq⟩
  have hrequired (t: Nat) (ht: Cn u v t=true) :
      ∃ q ∈ Aa,aaZ t q=true∧ realized u v q:= by
    obtain ⟨q,hq,he⟩ := bw0 entry hm hu hv ht
    exact ⟨q8 q,hbase hq,he,hreal hq⟩
  obtain ⟨hEdge,hPos⟩ := dh8 hcolors hrequired
  exact aTq (hv ▸ gJ (support p) 1 2) vcap
    (fun _ hi hb=> dXh (eCE entry hm hu hv) hi hb) hEdge hPos
end tB
end
section

end
section
namespace aY
def axt: List (Nat × Nat):= (aV.pairs 15 15 146 0x98a1c0c12a8703018b1c0c02aa703088b140e2228503808b140e222a503488a540d12a850340aa940d022d503488a540c82ac503188b140c22285030e061314181c4c50326131408994c50a071116281844582071116281a4454a069114a81944523261114889944522079114889c4451a0711142818445098a0c0e122c303848a2c0e062c303808aac0e122a303448a0c0d022a303418a8c0c9228b03148a8c0c12283030e060954281a255032609540c18a5506070916181a24546060915081a24543068914981c245160629144c9824513062914481e245160689141818245098a064c222919304aa064c1228993018b060e1229183418a460c8628183208a460c92a8183148a260c462c183118a260c422d183118a460c0628183088a244e02aa113498a044ca22911320aa844c82a9113208aa44c82a891310aa044c422891310aa244c02a8113088a440f1228903c08b440f022a903c88b040e022c103848a840d022a103418b040cc2aa103308b440cc22a903318a440c822910320aa240c4228903108a040c38180c5860703160c1c0c58306231608198c5860643150c190c52306031488190c5230623144c190c50306031428188558e060155281a05542268155089905542066155089905522262154489805512062154489885502260154281a045a3062116881e045a2066116a81c04582070116181c04552264115481e04552066115581a045420681150c190452206411488988451206211448180450)
def ahY: List cZ:= axR ++ axS ++ axT ++ axU ++ axV ++ axW ++ axX ++ axY ++ axZ ++ ay0 ++ alT ++ alU ++ alV ++ alW ++ alX ++ alY ++ alZ ++ am0 ++ am1 ++ am2 ++ am3 ++ am4 ++ am5 ++ am6 ++ am7 ++ am8 ++ am9 ++ ama ++ amb ++ amc ++ amd ++ ame ++ amf ++ amg ++ amh ++ ami ++ amj ++ amk ++ aml ++ amm ++ amn ++ amq ++ amr ++ amt ++ amu ++ amv ++ amw ++ amx ++ amy ++ amA ++ amB ++ amC ++ amD ++ amE ++ amF ++ amG ++ amH ++ amI ++ amJ ++ amK ++ amL ++ amM ++ amN ++ amO ++ amP ++ amQ ++ amR ++ amS ++ amT ++ amU ++ amV ++ amW ++ amX ++ amY ++ amZ ++ an0 ++ an1 ++ an2 ++ an3 ++ an4 ++ an5 ++ an6 ++ an7 ++ an8 ++ an9 ++ ana ++ anc ++ ane ++ anf ++ anh ++ ani ++ anj ++ ank ++ anl ++ anm ++ ano ++ anp
lemma dpi: ahY.all (evaluate 656 0 5)=true:= by
  simp only [ahY,Z7,bx9,bxa,bxb,bxc,bxd,bxe,bxf,bxg,bxh,bxi,bao,bap,baq,bau,bav,baw,bax,bay,baA,baB,baC,baD,baE,baF,baG,baH,baI,baJ,baK,baL,baM,baN,baO,baP,baQ,baR,baS,baT,baU,baV,baW,baX,baY,baZ,bb0,bb1,bb2,bb3,bb4,bb5,bb6,bb7,bb8,bb9,bbc,bbe,bbf,bbg,bbh,bbj,bbk,bbl,bbm,bbn,bbo,bbp,bbq,bbr,bbs,bbt,bbu,bbv,bbw,bbx,bby,bbz,bbA,bbB,bbC,bbD,bbE,bbF,bbG,bbH,bbI,bbJ,bbK,bbL,bbM,bbN,bbO,bbP,bbQ,bbR,bbS,bbT,bbU,Z4]
end aY
end
section
namespace gX.lO
private lemma dj1: i9 (qX[0]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj2: i9 (qX[1]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj3: i9 (qX[2]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj4: i9 (qX[3]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj5: i9 (qX[4]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj6: i9 (qX[5]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj7: i9 (qX[6]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma dj8: i9 (qX[7]?.getD ⟨[],0,[]⟩)=true:= XJ
lemma dRq: qX.all i9=true:= by
  have listing: qX =
      [(qX[0]?.getD ⟨[],0,[]⟩),
       (qX[1]?.getD ⟨[],0,[]⟩),
       (qX[2]?.getD ⟨[],0,[]⟩),
       (qX[3]?.getD ⟨[],0,[]⟩),
       (qX[4]?.getD ⟨[],0,[]⟩),
       (qX[5]?.getD ⟨[],0,[]⟩),
       (qX[6]?.getD ⟨[],0,[]⟩),
       (qX[7]?.getD ⟨[],0,[]⟩)]:= rfl
  rw [listing]
  simp only [ZB,ZC,dj1,dj2,dj3,dj4,dj5,dj6,dj7,dj8,Z4]
private lemma cTb: i9 (z5[0]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma cTc: i9 (z5[1]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma cTd: i9 (z5[2]?.getD ⟨[],0,[]⟩)=true:= XJ
private lemma cTe: i9 (z5[3]?.getD ⟨[],0,[]⟩)=true:= XJ
lemma dFx: z5.all i9=true:= by
  have listing: z5 =
      [(z5[0]?.getD ⟨[],0,[]⟩),
       (z5[1]?.getD ⟨[],0,[]⟩),
       (z5[2]?.getD ⟨[],0,[]⟩),
       (z5[3]?.getD ⟨[],0,[]⟩)]:= rfl
  rw [listing]
  simp only [ZB,ZC,cTb,cTc,cTd,cTe,Z4]
end gX.lO
end
section
namespace qu
def g8 (off cnt: Nat): Bool :=
  (Z9 cnt).all (fun j =>
    (dSN (off+ j)).checked (j8.aN.clause (off+ j)))
lemma fG {off cnt: Nat}
    (check: g8 off cnt=true) :
    ∀ j< cnt, ∃ r: Tagged,r.checked (j8.aN.clause (off+j))=true:= by
  intro j hj
  exact ⟨_,(List.all_eq_true.mp check) j (List.mem_range.mpr hj)⟩
def jA (j: Nat): Prop :=
  ∃ r: Tagged,r.checked (j8.aN.clause j)=true
lemma fO {a b: Nat} (L : ∀ j< a,jA j)
    (R : ∀ j< b,jA (a+j)) : ∀ j< a+b,jA j:= by
  intro j hj
  by_cases h: j< a
  · exact L j h
  · have hk: j-a< b:= by omega
    have he: a+(j-a)= j:= by omega
    exact he ▸ R (j-a) hk
lemma cgo (H : ∀ j< 11052,jA j) :
    ∀ c ∈ j8.cDw, ∃ r: Tagged,r.checked c=true:= by
  intro c hc
  change c ∈ (Z9 11052).map j8.aN.clause at hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact H j (List.mem_range.mp hj)
end qu
end
section
namespace bF.Recursive.abk
private def Ak: List (dH plan):= dH.rows plan 40 0x4021cc0872021a80871021a408680218101a033a00ce4033480cda0232808e80232008e60235808d40238808d20234008c041500994026c009ac0272009a80271009a40261009c002680098042a0036000e40038800d2003
private lemma D9: Ak.all dH.ok=true:= XJ
private def yJ: List (dH plan):= dH.rows plan 40 0x1e5125d111d11d111a073a01cd8073201ce6073581cd4073101ce2073481ce0073038540c65031b00c73031ac0c6a031880c71031840c700318182a053a014d80532014d60539014c40534814d0053a810da0432810d8043
private lemma Da: yJ.all dH.ok=true:= XJ
private def yT: List (dH plan):= dH.rows plan 40 0x3002a030002a0002941041522108882c5091540e05ea80e05e540e02eac0e02ea80e02e400e02e300a02e280a02e140401e5c9489947994979417949e845e841e84bc84cb847b843b848a84e984a884d0845c446a44
private lemma Db: yT.all dH.ok=true:= XJ
private def Bc: List (dH plan):= dH.rows plan 40 0xbd070c990714b2c7b60207b20207aa0207544207504207281d6d1a5184075546346001d4a065b069061019541ab1a319b19318b1800550c628116a1a219218a1a91a1186035446000d681a0186015
private lemma ED: Bc.all dH.ok=true:= XJ
private def Bd: List (dH plan):= dH.rows plan 40 0x62acb2156580ab2e80a8d50051a80523400446981e2d103c5a0078b440d16801a2d30245a0048b540716a00e2d201c5aa028b500516900a2d500c5a8018b480316a8022d40045a4008b500c1688142d00285a2030b4c041688082d00105a2010b440016a2484964bd0704bd0760bd07
private lemma EH: Bd.all dH.ok=true:= XJ
private def Bh: List (dH plan):= dH.rows plan 40 0x3159580acaf0563702b1b7158da8ac6cc563622b1be1585e0ac2e05616e2b0b3158588ac2f255f7a2afbc157dc8abed855f642afb4957584abaf055d722aeb71575a8abacc55d622aeb01575ecab6e655b652adbe156de8ab6e055b692acbd1565e0ab2e4559682acb
private lemma EI: Bh.all dH.ok=true:= XJ
private def F3: List (dH plan):= dH.rows plan 40 0x415c5a4adef856f6e2b7b315bd90adec456f602b7bc15b5c0adadc56d6a2b6b315b588adaf056b702b5b715ada8ad6cc56b622b5bd95a5e4ad2f8569782b4ba15a5b8ad2d8569662b4bc159dc0acedc5676a2b3b3159d88acef85657a2b2bc1595c0acad8565682b2b
private lemma MW: F3.all dH.ok=true:= XJ
private def Jr: List (dH plan):= dH.rows plan 40 0x215f588afac057d782bdba15edc8af6e057b6a2bdb315ed88af6f2579672bcbe15e5e0af2e85796e2bcb215e5f4aeee2577692bbb415dd90aeec4577652babe15d5c0aeadc575662bab115d5e4ae6f4573782b9b915cdb0ae6c85737b2b8be15c5e8ae2ec571702b8b
private lemma MY: Jr.all dH.ok=true:= XJ
private def Jt: List (dH plan):= dH.rows plan 40 0x7162590b12c45897a2c3ba161dc0b0edc5876c2c3b5161d98b0ec0587792c2b09615e8b0af0585742c2b6161598b0ac8585792c1ba960de8b06f05836c2c1b2160df4b02d2581682c0b2160588b02c0581672bfbe15fde0afee857f6e2bfb315fda4afad057d662beb
private lemma MZ: Jt.all dH.ok=true:= XJ
private def Ju: List (dH plan):= dH.rows plan 40 0x41655ecb26da5937c2c9bd164dd8b26d05937b2c8b99645f0b22f4591702c8b41645a4b1ec658f7c2c7b8163db8b1ed858f662c7b2163d88b1ef258d6f2c6bd1635e0b1ae458d642c6bc962d9cb16f858b782c5ba162db8b16c858b792c4b79625f0b12f0589702c4b
private lemma N4: Ju.all dH.ok=true:= XJ
private def Fp: List (dH plan):= dH.rows plan 40 0x416c598b62e85af662d7ba16b598b5ade5ab662d5ba16a598b52de5a7662d3ba169598b4ae85a3662d1b49685d0b42e859f662cfba167598b3ad059b662cdb49665d0b32c1992cbb3965df0b2ee8597702cbb7165da8b2ecc5977b2cabe1655e8b2aec595702cab
private lemma Nm: Fp.all dH.ok=true:= XJ
private def Fv: List (dH plan):= dH.rows plan 39 0x7385d7662ebba175598baae85d3662e9b4174598ba2d25cf742e7b4173598b9ae85cb662e5ba172598b92d05c7662e3ba171598b8ad05c3662e1ba170598b82e85bf662dfba16f598b7ae85bb662ddba16e598b72d25b7742dbb496d5d0b6ad25b3742d9b
private lemma Np: Fv.all dH.ok=true:= XJ
def vF: tL plan :=
  ⟨.mixed 0 1,Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju ++ Fp ++ Fv,10,0x80000470002b0000020c000bc19000380005100000000530000020c0000053180190004c1380000080000000008006452000000644e00000000800000020c340000020c4e064640004c12800000480002800080000510000020000000830d0000a00000017000280008313800144640000020c00000830884c18c0000080000470000020c4e00000000830002f0003800051000443d45215449000003d00020c00000f40008314800000f4000003d00020c1916c00000480000a00027130000005b000490000020c000008316c0000083124191540014400000f4000003d0170008300000afc0004000002c909c0020c000bc00002bf0001000000b2427000830d0000a000002c91445b0000020c00000830d0001444c18c0000010000830002f000003d00020c4e0000009c000400020c340000020c000bc00b2400000f4000830d0170000020c000bc0000083ab800000830002f0000020eae05c640004400000b245112850000000a0000c800002cb00000b2c530000014c281800000000b0c18000760005100032000000a00020c0010c001444d0000014c00000530d000000530000014c280000014c430000014c511346016c000004e0007600051000000a00010c001444d0000020c00000f50008313800144000002800083000430005113464128000007700032000001dc58000280000020c000002b0000020c630d0000a0001445b000000ac000008318c0010c000a0001444a1540000027000860000009c2200051000002180010c001444d000003d400000f509c0020c000002700083000350002b0d000000002180010c00144f513464000003d400000f509c0020c0000027000830d0000a0001440011055124000007700032002c9000280000004000000f51900020c0009800002c910c00000f50a000000f41445b000000400020c0009800000001dc000c8f519000002c900032000260006410c00000f50a000000f4000003d464000003d01f1444a0000004000000f51900020c00000f4000320006410c00000f50a000000f4000003d46414400000f5000003d017000003d4641104914000000002242b00000144000c8000005118000000f5000890ac4e00000128000004a000001282f0005807c000005100074000320004305c000004a00000002c70600022400002c714400002c710c1f1804d000000003205c00000f5000003d42700089180000008900032000600000009c002242b0d0000000020c000008308817000000005100074000433d46013449000000cc00000003d4181900009c00224000008300051000f407c00000f50000004000000100c80009c1710c00000f50d450130540000016c00128000005b18c000005b0002f0004915000002c2000003d40005c001503514400000f4000000d400000f405c4a000003d4000002f000f405c6300000000f405c00000f40001010c54000003d400000f50400006000000003d00f05c00000f40001018c51130000004a0000016c000005b208000c800098000002610c0000032000001dc431281700000000f412851000000002f05c00000f41444c000000bc000d400000320002f00051000443d4491544f0000020c000e000000003d04e0008300000000833d4000000020cf518c5b00000ab800224000c800002ae0000a00089000471384c140000008300038000260000020c00098000000020c00098f516c00002ae000890004700026130501540000083000002000011c5b000003d00020c00000f4000003d0190008316c4e00000224000c800000f400089000471384c0000020c0009800000002000011c00098f516c00000890002f00047000261305513400000000e0000003809850000000e000000380984d14400000290005100000ab80020c000e00009800002ae0008306400144500000000080000470003800026000513d44d12800000f4000830002f0000020c3400000224000c8003d04c000003d000000f40880020c000008900047000f413000000f4000003d022000830644e000002000011c000e0003d0000008000047002c30644a0000000080000470003800026000353d455000003d000000f4128000004a0bc000004a000001282f09c000004a000001282711c00138000985112400000f4000003d05100034000003d000000f513800000f509c0020c00000100002810c00000f5000003d00b000003d400000f406860000003d42f1444a00000000f500023000003d04316c00000f5000003d00b000003d400000f40007706860000003d400000f40684312800000f5000003d01a000003d400000f40684312444000003d000000f422400000f4000003d44e000003d427000003d08918000000f509800000f5000003d00b000003d000000f506060000003d42614400000f4000003d418000003d42610c00000f50d44c1500000000130630000013000000003d038098000d45500000000f50e000000f40d4540000005800098001500000026000003d416000003d4630e000000003d026000003d054000003d06312451000003d400000f50d400000f51444a13c00000830000020c00000f400083138500000020c000000020cf500000000833d4631405b0000020c000980000083000260000000083000263d45b140550000020c00000830002f16c00000f400083000003d4000900020c5b138000008300026000000008000047000263d45b1544d00000002c114000000f4000003d04700026134510000020c000980014400000f50000a0008300026000003d45114000000002000011c0009800144f51344a000000cc00000f509c0020c00000830002f0000020c3418c000000020c000bc00110f51540000000218000c8000bc00098f512800000f40001a000003d463000003d426144490000020c00000830d0000000020c001440010cf512800000003d45b000003d44a00000000863d4491105400000224000c800000f50000a0008900032140000980000083000380002b0002600000ab80020c000e00009800000f50000a0008900032178501280000083000380002b000003d4000280020c000e000000f50000a00089000321785018c0000000224000c8f5000260000000083000380002b00026000353d44a0000000083000380002b3d4631240000000b04000d800000f4000003d0600e000000f509850000003d00006800000f518c00000f509849144000000020c000e0f5000003d4260000000080000470003800026000353d44a000000008000047000383d46300000000f405c00000f518c00000f509851134000000021800000890003200043178f51504c0000020c000008316c000008300000000830002f3d45b18c000005b0000016c8200032000270002f0000005c00000f50d4441540000034000320002f00000000f516c00000f41244415000000f4000003d40006000000f405c3514400000001dc000d4000c8000007c10c00144f512800000000d4000002f3d455000000bc00000353d054000000d4000002f3d44a000000002f3d463000003d40008400000f408c00000f5000180d400000f509c00000f409800000f405c00000f518c511304f14856000000a400000000a41914000000003d0500006418000144000002f13000000000a43400000000100bc0000029000f40d05000000000f41400019060000000bc003d44c18c00000290000000029000f40645000000000f414000190600004c00051000002000011c00000f400080000003d04700051140000005300000000f4140001900020019180000002f000f51306316c000002f00035000000d4510000004000000f40d000000f50d40000010000003d4351445000000000f4140001900000053000640d460000003d000000f5000180c800000003d400000f50bc15000003d43810c000d400000f51804c000001d8000bc00000100000010c003d00b000003d435000003d4000545114000000003d05000000000f41404300000000f41403400000000433d4640000014c001903500000000f4140001900000053000640d45118000000350002f000000bc003d415000003d4601305b1500000047000280000011c000a050000000d0000a00009c00000f4000003d034000003d4271400000034000271906000000200000002f11c000a000000f400080000003d034000000bc47000000d0000dc2814000000003d050000640000014c8000000000f4140001903418063000000c800000320d0000d400002bb0a000000340002700000aec1000032000000bc000c8000005b04043000003d400000f516c000003402c28000003d40005c3514000000003d0500000004043000640000014c001902800000000f41400019034000000001014000000f51903518054000000005b0bc000005b0c800124000000014c540000014c3518000000f4000003d025000003d4000001005c35000003d000000f504000000f4000003d41016c00000f500000040170d44714051000003d400000f52240011c000000014017144000008000051000f4000003d000000f505400000f52242b000003d400000f50bc00000f4000000402f05c4718c000005100074000f400000000f505400000f405c3200000000f5054000001005c4300000000f405c35000000bc000d4000008600051000433d4601504c148000002f0000011c19000000d0000640000038000003d0000e02f11c63000000002f3d000000880d0000002f000f51300000035000000d4470005f11054000000bc0000047064000002f000002000011cf518c000002f00035000002200010cf51505b000000008010c00144003d000000f40d000000f4000003d034000000bc003d438130000000007c15000270000007c3800000000f50545b000000005b0000016c0a00027144170000004000000f50a00009c0000010000003d4280002716c00000f50e02f11c00000003d435000380000002800000f40500000015000000281716c000e00017c00000f41244711052154000002f0003500000000f414000000530d460000000bc000d400000473d455000003d40006000000f50002600018000003d400098000602f0003511c4c000000002f0dc000d40000043000473d464000000bc000d400000003d05000000000f41404300000000f4140340000014c3500000000f414000000530d451180000002f000350000010c0011cf515400000f500018000003d40006000000f5000180bc000d44713000000000bc37000350000010c0011cf51905b000000bc000d400000003d050000002000000080000f41404300000000f41403400000040350000014c000005309400000530d42800000000f41400000000040500d451180000002f00035000000008010c00144000002f11c0000047110f515400000f4000003d034000000bc003d43800000002ad05c35000003d426000003d40006000000f40002605c0000000ab4001e0170d400000003d415000003d0170bc47130000002f000000bc3800035000000008010c000e000144000002f11c0000047110f51905212800002bb000000d0000bc000d454000000bc4a000000d0000bc63000003d400002c10d451000000c800000f40002f000351500000032000003d0000402f000003d000040351280000032000003d0000402f18c00000f4000003d04a000003d000000f412835000003d42700000b0400002c10543800000b0410000003d000040631444c00000128000002f1500018c000003200000000f4038000002f000f405c000000e00018000170d454000003d000040000002f000f405c00000f4000100d44a000003d000040000002f000f405c6313000000f50000008400000f403800000f405c00000f504000000f40001018c4c1445b00000002bb0c4000004a0940000034040000c80009c00000003d0370bc00000f4000003d04a144000002f000000bcf413000000003d037000003d049000003d000000f40d45f000003d04c110000003500043000000c8000bc001440000025110f516c5513c00000003d43800047000003d426000003d400000890d0000003811c63000003d400000880d000000002200010cf5130000d454000003d0000003718c00000f4000003d03815000000003d0540d44f00000000f50e00011c00000f509800000003d43800000000380bc4718c00000f5000001dc0011c3400000000890002600047000433d44c000003d435150000008300037000003d0260000020c000dc00000380bc63000000d0000c800000f4000003d0380bc00000f40d45413c52000003d000000f505400000f518c000d400000f400000000f415000000f509c00000f40982f000003d46300000000f4000003d4150bc00000f518c380003511c00000f4000003d415000003d4630000009800000f5150000e035000003d000000f405c00000f5000003d4540bc00000f509c00000f409800000f518c00000f400000000f50bc15000003d4630e000000003d0170d44714800000f4000003d023000003d026000003d063000003d000000f408c00000f409800000f418c38000003d40006035000003d000000f415000000f509c00000f409800000f418c00000f4000003d023000003d026000003d0630e000000f4000003d054000003d427000003d026000003d4380d45213c51000000bc000002f0e0000004f000470d4000008900026000001dc4300035000510000014447000001dc00000800002610c000e0000d400144000002f11c523d44a0000000089000473d400000f509800000260000020000098000e0000d4000002f11cf51280000000200000e0000002f11cf518c0000035000001dc000e00011c0010c000d4f51500000032000000bc0000077000320002f000353d455000000bc0000077000320002f000353d44a00000000320002f3d463000000bc000002f3d45413c00000f400036000003d454000003d000000f505438000003d000000f5150000e035000003d426000003d400000003d454000003d44a000003d000000f505438000003d427000003d4260bc00002c105c00000f518c0000000b04170d447000003d000000f4000003d054000003d04a000003d000000f418400000f5128380bc00000f509c00000f409800000f403800000f405c00000f518c00000f500018000003d0170d44f1445b1584b⟩
lemma vH: vF.Fj=true:= by
  change (Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju ++ Fp ++ Fv).all dH.ok=true
  simp only [Z7,Z4,D9,Da,Db,ED,EH,EI,MW,MY,MZ,N4,Nm,Np]
end bF.Recursive.abk
end
section
def P8.y45 : Nat := 0x1100271d220102ae1c444430343018ee10021e02201af0e400ea180053001ad0750b086c042f02f743348640008145282c9ec3883ad51cd4086e059b0a414c3828640c312c34d0a214c21e6194e7b08d12f8fcff10c510c35c2c47c202437396116165008434381e04808dec5901a3a28725dfe4018d644fa78c001816f1a750c3b21168286f05a60a1d0468429f0d1d8d828a180219f3e80100496c7059040b51b1130e800380b6a9200abc159448885050806550a32042682eb4f048e1510e142c220004a6951f0611ecd900cf8f3ddee105150e200c2a1c58104f05818e06f081a14e0761021e3d4589a801298753b0f7ffc8202219b811a028b1c03211146a7051e9e0a263101424d4890076e81870b010096200493d2a410a82aac318104190a20041f0c800344bc1820b811586072c0608da183051e863a9e8201e0e002deb3200a361060201a060a31050b101d850a0610300a062f038246e25cc00a853fff210136ff61804960b050c0c349ca8c892504f0811223be1ec05001928191c4fbfc8234140a601468043000a20013d0e202103161e0e7ffe44117ffddeaf79c40801307385f08e4381c0f047809047811e18a8735b1ebfa100e188543e702308690026147a82c7bfc3080564820a3136001e044102fc410c85024f861ae0b2104250c9f7010282e19ff800b847298544f047d8690030c2cb0e32c1c0eebff3d067e800a838006fa0270faff513b17030a90a857f12bff062f3a0bc188e3c7d0c0575bf3e07c502948f02807f81f3168344f33017d861babecf7010105fc3ca30dfa1bfc17e410300fafe000e0600f7830041ff01f20f83c440ed082c3dd867a9faf1ff0428570c313bfe2848a1c60020934b93e0b100580ac68f42cb01433f807dbc410a1a743080f48818863fa9def01d24990cb717fb640118f410a410079ffb685c12b010a199090896907af101690e000ac29a473dc050483ff14060a0304190da6185855800a123001a04e82b4c35ff8411b6960c204860d1a8e410c20fa1840280410581040a100131c0e184082000bff7fc08241f2d422c342be6087f8ef0076149050100311850ba18061ff7ff81ea0e028006532aff818fc5f1f857d7b5dd0500761eff034dc2a260a491c810ed1d350dc12003f5fd0b4120ddeeb918280be2f2ff8100b108565c041886c2c0a07c1c1a1403f7038038521861b0e8240421fcd0ec30ae56ff834da162b861389bff0106ab5a38290df9e9e202a19e0f03030514021b0ac08071b180800185c4078b4bfe01007c3e0807682dff009fda09007e0801072b1bfe0088480802005cafc
end
end
end
end

section
open Bool renaming and_self → Z4
open List renaming flatten_cons → Z5, all_append → Z6, flatten_nil → Z7, append_nil → Z8, map_cons → Z9, map_nil → ZA, mem_of_getElem? → ZB
open cP.Rule renaming linkPos → zLP, noRainbow → zNR, matchPos → zMP, matchWitness → zMW, balanceCut → zBC

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace aY
def axu:List (Nat × Nat):=(aV.pairs 15 15 36 0x9149850a49260c29149830a43660c290c9830a41260c2914981aa45260629149810a22951268a8d40d22295034889540d22235034888540d2229502c88a5409a2295024c18524930a148a4c185229303548a4c0c5229302148a4c18521b30614864c185209281a4546a24d114a81a4452a059114a8134452a049114a81a444aa069111a81a4442)
private def ae9:List (Unit→List cZ):=
  [(fun _=>bbV),
   (fun _=>bbX),
   (fun _=>bc8),
   (fun _=>bcn),
   (fun _=>bcB),
   (fun _=>bcM),
   (fun _=>bcX),
   (fun _=>bd9),
   (fun _=>bdl),
   (fun _=>bdw),
   (fun _=>aWp),
   (fun _=>aWq)]
private lemma aUv :
    ((ae9.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [ae9,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bxj,
    bxk,
    bxl,
    bxm,
    bxn,
    bxo,
    bxp,
    bxq,
    bxr,
    bxs,
    bbY,
    bbZ,Z4]
private def aea:List (Unit→List cZ):=
  [(fun _=>aWr),
   (fun _=>aWs),
   (fun _=>aWt),
   (fun _=>aWu),
   (fun _=>aWv),
   (fun _=>aWw),
   (fun _=>aWx),
   (fun _=>aWy),
   (fun _=>aWz),
   (fun _=>aWA),
   (fun _=>aWB),
   (fun _=>aWC)]
private lemma aUw :
    ((aea.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aea,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bc0,
    bc1,
    bc2,
    bc3,
    bc4,
    bc5,
    bc6,
    bc7,
    bc9,
    bcb,
    bcc,
    bcg,Z4]
private def aeb:List (Unit→List cZ):=
  [(fun _=>aWD),
   (fun _=>aWE),
   (fun _=>aWF),
   (fun _=>aWG),
   (fun _=>aWH),
   (fun _=>aWI),
   (fun _=>aWJ),
   (fun _=>aWK),
   (fun _=>aWL),
   (fun _=>aWM),
   (fun _=>aWN),
   (fun _=>aWO)]
private lemma aUx :
    ((aeb.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aeb,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bch,
    bci,
    bcj,
    bck,
    bcl,
    bcm,
    bcp,
    bcq,
    bcr,
    bcs,
    bcu,
    bcv,Z4]
private def aec:List (Unit→List cZ):=
  [(fun _=>aWP),
   (fun _=>aWQ),
   (fun _=>aWR),
   (fun _=>aWS),
   (fun _=>aWT),
   (fun _=>aWU),
   (fun _=>aWV),
   (fun _=>aWW),
   (fun _=>aWX),
   (fun _=>aWY),
   (fun _=>aWZ),
   (fun _=>aX0)]
private lemma aUy :
    ((aec.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aec,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bcw,
    bcx,
    bcz,
    bcA,
    bcC,
    bcD,
    bcE,
    bcF,
    bcG,
    bcH,
    bcI,
    bcJ,Z4]
private def aed:List (Unit→List cZ):=
  [(fun _=>aX1),
   (fun _=>aX2),
   (fun _=>aX3),
   (fun _=>aX4),
   (fun _=>aX5),
   (fun _=>aX6),
   (fun _=>aX7),
   (fun _=>aX8),
   (fun _=>aX9),
   (fun _=>aXa),
   (fun _=>aXb),
   (fun _=>aXc)]
private lemma aUz :
    ((aed.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aed,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bcK,
    bcL,
    bcN,
    bcO,
    bcP,
    bcQ,
    bcR,
    bcS,
    bcT,
    bcU,
    bcV,
    bcW,Z4]
private def aee:List (Unit→List cZ):=
  [(fun _=>aXd),
   (fun _=>aXe),
   (fun _=>aXf),
   (fun _=>aXg),
   (fun _=>aXh),
   (fun _=>aXi),
   (fun _=>aXj),
   (fun _=>aXk),
   (fun _=>aXl),
   (fun _=>aXm),
   (fun _=>aXn),
   (fun _=>aXo)]
private lemma aUA :
    ((aee.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aee,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bcY,
    bcZ,
    bd0,
    bd1,
    bd3,
    bd4,
    bd5,
    bd6,
    bd7,
    bd8,
    bda,
    bdb,Z4]
private def aef:List (Unit→List cZ):=
  [(fun _=>aXp),
   (fun _=>aXq),
   (fun _=>aXr),
   (fun _=>aXs),
   (fun _=>aXt),
   (fun _=>aXu),
   (fun _=>aXv),
   (fun _=>aXw),
   (fun _=>aXx),
   (fun _=>aXy),
   (fun _=>aXz),
   (fun _=>aXA)]
private lemma aUB :
    ((aef.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aef,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bdc,
    bde,
    bdf,
    bdg,
    bdh,
    bdi,
    bdj,
    bdk,
    bdm,
    bdn,
    bdo,
    bdp,Z4]
private def aeg:List (Unit→List cZ):=
  [(fun _=>aXB),
   (fun _=>aXC),
   (fun _=>aXD),
   (fun _=>aXE),
   (fun _=>aXF),
   (fun _=>aXG),
   (fun _=>aXH),
   (fun _=>aXI),
   (fun _=>aXJ),
   (fun _=>aXK),
   (fun _=>aXL),
   (fun _=>aXM)]
private lemma aUC :
    ((aeg.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aeg,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bdq,
    bdr,
    bds,
    bdt,
    bdu,
    bdv,
    bdx,
    bdy,
    bdz,
    bdB,
    bdC,
    bdD,Z4]
private def aeh:List (Unit→List cZ):=
  [(fun _=>aXN),
   (fun _=>aXO),
   (fun _=>aXP),
   (fun _=>aXQ),
   (fun _=>aHM),
   (fun _=>aHN),
   (fun _=>aHO),
   (fun _=>aHP),
   (fun _=>aHQ),
   (fun _=>aHR),
   (fun _=>aHS),
   (fun _=>aHT)]
private lemma aUD :
    ((aeh.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aeh,Z9,ZA,Z5,
    Z7,Z8,Z6,
    bdE,
    bdF,
    bdG,
    bdH,
    b4L,
    b4M,
    b4N,
    b4O,
    b4P,
    b4Q,
    b4R,
    b4S,Z4]
private def aei:List (Unit→List cZ):=
  [(fun _=>aHU),
   (fun _=>aHV),
   (fun _=>aHW),
   (fun _=>aHX),
   (fun _=>aHY),
   (fun _=>aHZ),
   (fun _=>aI0),
   (fun _=>aI1),
   (fun _=>aI2),
   (fun _=>aI3),
   (fun _=>aI4),
   (fun _=>aI5)]
private lemma aUE :
    ((aei.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aei,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b4T,
    b4U,
    b4V,
    b4W,
    b4X,
    b4Y,
    b4Z,
    b50,
    b51,
    b52,
    b53,
    b54,Z4]
private def aej:List (Unit→List cZ):=
  [(fun _=>aI6),
   (fun _=>aI7),
   (fun _=>aI8),
   (fun _=>aI9),
   (fun _=>aIa),
   (fun _=>aIb),
   (fun _=>aIc),
   (fun _=>aId),
   (fun _=>aIe),
   (fun _=>aIf),
   (fun _=>aIg),
   (fun _=>aIh)]
private lemma aUF :
    ((aej.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aej,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b55,
    b56,
    b57,
    b58,
    b59,
    b5a,
    b5b,
    b5c,
    b5d,
    b5e,
    b5f,
    b5g,Z4]
private def aek:List (Unit→List cZ):=
  [(fun _=>aIi),
   (fun _=>aIj),
   (fun _=>aIk),
   (fun _=>aIl),
   (fun _=>aIm),
   (fun _=>aIn),
   (fun _=>aIo),
   (fun _=>aIp),
   (fun _=>aIq),
   (fun _=>aIr),
   (fun _=>aIs),
   (fun _=>aIt)]
private lemma aUG :
    ((aek.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aek,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b5h,
    b5i,
    b5j,
    b5k,
    b5l,
    b5m,
    b5n,
    b5o,
    b5p,
    b5q,
    b5r,
    b5s,Z4]
private def ael:List (Unit→List cZ):=
  [(fun _=>aIu),
   (fun _=>aIv),
   (fun _=>aIw),
   (fun _=>aIx),
   (fun _=>aIy),
   (fun _=>aIz),
   (fun _=>aIA),
   (fun _=>aIB),
   (fun _=>aIC),
   (fun _=>aID),
   (fun _=>aIE),
   (fun _=>aIF)]
private lemma aUH :
    ((ael.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [ael,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b5t,
    b5u,
    b5v,
    b5w,
    b5x,
    b5y,
    b5z,
    b5A,
    b5B,
    b5C,
    b5D,
    b5E,Z4]
private def aem:List (Unit→List cZ):=
  [(fun _=>aIG),
   (fun _=>aIH),
   (fun _=>aII),
   (fun _=>aIJ),
   (fun _=>aIK),
   (fun _=>aIL),
   (fun _=>aIM),
   (fun _=>aIN),
   (fun _=>aIO),
   (fun _=>aIP),
   (fun _=>aIQ),
   (fun _=>aIR)]
private lemma aUI :
    ((aem.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aem,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b5F,
    b5G,
    b5H,
    b5I,
    b5J,
    b5K,
    b5L,
    b5M,
    b5N,
    b5O,
    b5P,
    b5Q,Z4]
private def aen:List (Unit→List cZ):=
  [(fun _=>aIS),
   (fun _=>aIT),
   (fun _=>aIU),
   (fun _=>aIV),
   (fun _=>aIW),
   (fun _=>aIX),
   (fun _=>aIY),
   (fun _=>aIZ),
   (fun _=>aJ0),
   (fun _=>aJ1),
   (fun _=>aJ2),
   (fun _=>aJ3)]
private lemma aUJ :
    ((aen.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aen,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b5R,
    b5S,
    b5T,
    b5U,
    b5V,
    b5W,
    b5X,
    b5Y,
    b5Z,
    b60,
    b61,
    b62,Z4]
private def aeo:List (Unit→List cZ):=
  [(fun _=>aJ4),
   (fun _=>aJ5),
   (fun _=>aJ6),
   (fun _=>aJ7),
   (fun _=>aJ8),
   (fun _=>aJ9),
   (fun _=>aJa),
   (fun _=>aJb),
   (fun _=>aJc),
   (fun _=>aJd),
   (fun _=>aJe),
   (fun _=>aJf)]
private lemma aUK :
    ((aeo.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aeo,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b63,
    b64,
    b65,
    b66,
    b67,
    b68,
    b69,
    b6a,
    b6b,
    b6c,
    b6d,
    b6e,Z4]
private def aep:List (Unit→List cZ):=
  [(fun _=>aJg),
   (fun _=>aJh),
   (fun _=>aJi),
   (fun _=>aJj),
   (fun _=>aJk),
   (fun _=>aJl),
   (fun _=>aJm),
   (fun _=>aJn),
   (fun _=>aJo),
   (fun _=>aJp),
   (fun _=>aJq),
   (fun _=>aJr)]
private lemma aUL :
    ((aep.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aep,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b6f,
    b6g,
    b6h,
    b6i,
    b6j,
    b6k,
    b6l,
    b6m,
    b6n,
    b6o,
    b6p,
    b6q,Z4]
private def aer:List (Unit→List cZ):=
  [(fun _=>aJs),
   (fun _=>aJt),
   (fun _=>aJu),
   (fun _=>aJv),
   (fun _=>aJw),
   (fun _=>aJx),
   (fun _=>aJy),
   (fun _=>aJz),
   (fun _=>aJA),
   (fun _=>aJB),
   (fun _=>aJC),
   (fun _=>aJD)]
private lemma aUM :
    ((aer.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aer,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b6r,
    b6s,
    b6t,
    b6u,
    b6v,
    b6w,
    b6x,
    b6y,
    b6z,
    b6A,
    b6B,
    b6C,Z4]
private def aes:List (Unit→List cZ):=
  [(fun _=>aJE),
   (fun _=>aJF),
   (fun _=>aJG),
   (fun _=>aJH),
   (fun _=>aJI),
   (fun _=>aJJ),
   (fun _=>aJK),
   (fun _=>aJL),
   (fun _=>aJM),
   (fun _=>aJN),
   (fun _=>aJO),
   (fun _=>aJP)]
private lemma aUN :
    ((aes.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aes,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b6D,
    b6E,
    b6F,
    b6G,
    b6H,
    b6I,
    b6J,
    b6K,
    b6L,
    b6M,
    b6N,
    b6O,Z4]
private def aeu:List (Unit→List cZ):=
  [(fun _=>aJQ),
   (fun _=>aJR),
   (fun _=>aJS),
   (fun _=>aJT),
   (fun _=>aJU),
   (fun _=>aJV),
   (fun _=>aJW),
   (fun _=>aJX),
   (fun _=>aJY),
   (fun _=>aJZ),
   (fun _=>aK0),
   (fun _=>aK1)]
private lemma aUO :
    ((aeu.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aeu,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b6P,
    b6Q,
    b6R,
    b6S,
    b6T,
    b6U,
    b6V,
    b6W,
    b6X,
    b6Y,
    b6Z,
    b70,Z4]
private def aev:List (Unit→List cZ):=
  [(fun _=>aK2),
   (fun _=>aK3),
   (fun _=>aK4),
   (fun _=>aK5),
   (fun _=>aK6),
   (fun _=>aK7),
   (fun _=>aK8),
   (fun _=>aK9),
   (fun _=>aKa),
   (fun _=>aKb),
   (fun _=>aKc),
   (fun _=>aKd)]
private lemma aUP :
    ((aev.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aev,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b71,
    b72,
    b73,
    b74,
    b75,
    b76,
    b77,
    b78,
    b79,
    b7a,
    b7b,
    b7c,Z4]
private def aew:List (Unit→List cZ):=
  [(fun _=>aKe),
   (fun _=>aKf),
   (fun _=>aKg),
   (fun _=>aKh),
   (fun _=>aKi),
   (fun _=>aKj),
   (fun _=>aKk),
   (fun _=>aKl),
   (fun _=>aKm),
   (fun _=>aKn),
   (fun _=>aKo),
   (fun _=>aKp)]
private lemma aUQ :
    ((aew.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aew,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b7d,
    b7e,
    b7f,
    b7g,
    b7h,
    b7i,
    b7j,
    b7k,
    b7l,
    b7m,
    b7n,
    b7o,Z4]
private def aex:List (Unit→List cZ):=
  [(fun _=>aKq),
   (fun _=>aKr),
   (fun _=>aKs),
   (fun _=>aKt),
   (fun _=>aKu),
   (fun _=>aKv),
   (fun _=>aKw),
   (fun _=>aKx),
   (fun _=>aKy),
   (fun _=>aKz),
   (fun _=>aKA),
   (fun _=>aKB)]
private lemma aUR :
    ((aex.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aex,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b7p,
    b7q,
    b7r,
    b7s,
    b7t,
    b7u,
    b7v,
    b7w,
    b7x,
    b7y,
    b7z,
    b7A,Z4]
private def aey:List (Unit→List cZ):=
  [(fun _=>aKC),
   (fun _=>aKD),
   (fun _=>aKE),
   (fun _=>aKF),
   (fun _=>aKG),
   (fun _=>aKH),
   (fun _=>aKI)]
private lemma aUS :
    ((aey.map (fun p=>p ())).flatten).all (evaluate 657 4 5)=true:=by
  simp only [aey,Z9,ZA,Z5,
    Z7,Z8,Z6,
    b7B,
    b7C,
    b7D,
    b7E,
    b7F,
    b7G,
    b7H,Z4]
def aiV:List (Unit→List cZ):=
  ae9 ++
  aea ++
  aeb ++
  aec ++
  aed ++
  aee ++
  aef ++
  aeg ++
  aeh ++
  aei ++
  aej ++
  aek ++
  ael ++
  aem ++
  aen ++
  aeo ++
  aep ++
  aer ++
  aes ++
  aeu ++
  aev ++
  aew ++
  aex ++
  aey
def axl:List cZ:=(aiV.map (fun p=>p ())).flatten
lemma dpj:axl.all (evaluate 657 4 5)=true:=by
  simp only [axl,aiV,List.map_append,List.flatten_append,Z6,
    aUv,
    aUw,
    aUx,
    aUy,
    aUz,
    aUA,
    aUB,
    aUC,
    aUD,
    aUE,
    aUF,
    aUG,
    aUH,
    aUI,
    aUJ,
    aUK,
    aUL,
    aUM,
    aUN,
    aUO,
    aUP,
    aUQ,
    aUR,
    aUS,Z4]
end aY
end
section
namespace aY
open gX.Cover gX.lO nD
def cXu:List (Nat × Nat):=(ahY.flatMap fun r=>r.coeff.pairs) ++ axt
def aAr:List (Unit→List cZ):= [(fun _=>axR),(fun _=>axS),(fun _=>axT),(fun _=>axU),(fun _=>axV),(fun _=>axW),(fun _=>axX),(fun _=>axY),(fun _=>axZ),(fun _=>ay0),(fun _=>alT),(fun _=>alU),(fun _=>alV),(fun _=>alW),(fun _=>alX),(fun _=>alY),(fun _=>alZ),(fun _=>am0),(fun _=>am1),(fun _=>am2),(fun _=>am3),(fun _=>am4),(fun _=>am5),(fun _=>am6),(fun _=>am7),(fun _=>am8),(fun _=>am9),(fun _=>ama),(fun _=>amb),(fun _=>amc),(fun _=>amd),(fun _=>ame),(fun _=>amf),(fun _=>amg),(fun _=>amh),(fun _=>ami),(fun _=>amj),(fun _=>amk),(fun _=>aml),(fun _=>amm),(fun _=>amn),(fun _=>amq),(fun _=>amr),(fun _=>amt),(fun _=>amu),(fun _=>amv),(fun _=>amw),(fun _=>amx),(fun _=>amy),(fun _=>amA),(fun _=>amB),(fun _=>amC),(fun _=>amD),(fun _=>amE),(fun _=>amF),(fun _=>amG),(fun _=>amH),(fun _=>amI),(fun _=>amJ),(fun _=>amK),(fun _=>amL),(fun _=>amM),(fun _=>amN),(fun _=>amO),(fun _=>amP),(fun _=>amQ),(fun _=>amR),(fun _=>amS),(fun _=>amT),(fun _=>amU),(fun _=>amV),(fun _=>amW),(fun _=>amX),(fun _=>amY),(fun _=>amZ),(fun _=>an0),(fun _=>an1),(fun _=>an2),(fun _=>an3),(fun _=>an4),(fun _=>an5),(fun _=>an6),(fun _=>an7),(fun _=>an8),(fun _=>an9),(fun _=>ana),(fun _=>anc),(fun _=>ane),(fun _=>anf),(fun _=>anh),(fun _=>ani),(fun _=>anj),(fun _=>ank),(fun _=>anl),(fun _=>anm),(fun _=>ano),(fun _=>anp)]
lemma dPo: (aAr.map (fun p=>p ())).flatten=ahY:=by
  simp only [aAr,ahY,Z9,ZA,Z5,Z7,Z8,List.append_assoc]
def eAc:List (Nat × List (Nat × Nat × Nat)):= [
  (19,[(28,22,7)]),(21,[(26,22,7)]),(26,[(21,43,0)]),(28,[(19,43,0)]),(48,[(1136,4,6),(1104,76,6)]),(49,(aV.triples 11 7 3 9 0x1e0451ef2a8b4a563a3ab1d1d508402c11f1630e0f045478)),(50,(aV.triples 12 7 3 9 0x2c34522e7148a9c14e8f153a3c506550508f434c391518e474)),(51,(aV.triples 12 7 3 15 0x1c4552707145a485a091457a3c58e8e163a3554e8d452228784794d08f45a23d0570e455c3816a8e03c)),(52,(aV.triples 14 7 3 9 0xb2e452ce045209245409245068c412e8a41247a470a38454c24474)),(56,(aV.triples 15 7 3 9 0x12644514e0228b491161a488a1114470e78028e3d01468e08b1068478)),(60,(aV.triples 15 6 3 13 0x1bc474b9a478f74452f5a451d3c412f1c454f1a45851841aafa0518f0055ce003367045a250455)),(80,[(4208,4,1),(4144,76,0)]),(81,(aV.triples 13 6 3 9 0x27f031dd44c546138d144e345130a840e11c038c681e291078)),(82,(aV.triples 13 7 3 9 0x6978348ea06912c05024c0a745832e8b0614e61c28d819211072)),(84,(aV.triples 14 7 3 9 0xb0d0346df034c9f012c8b032c8b030a59012c45072a41052c35032)),(85,(aV.triples 14 7 3 15 0xb11134cff031c9603ce89113c8b038c8a038c89132c8911268a078a71152a4103ca41013c35033c3403ca3405a)),(88,(aV.triples 15 7 3 9 0x1a6d0314dc818e4b40e325a060d15070680018a4100c68d2070869078)),(90,(aV.triples 15 6 3 13 0x1c5072ba1878f7503434d014d4183172901cd15032d118386f00552e8831ee0033c8903ca41033)),(120,[(16433,28,6),(49,28,7),(16465,30,3),(81,30,4)]),(274,[(16404,77,0)]),(276,[(16402,77,7)]),(304,(aV.triples 15 7 3 9 0x26c450d3202804911c02480e108405123c228e1c15470e0aa1474451)),(305,[(1361,14,6),(1360,36,0),(1105,64,5)]),(306,(aV.triples 15 7 3 21 0x129447413662809b2140b988a512c054692039348314424886812441409201a0481457a380e94f053443e42961c10570e0aa9870552c3828a61c11568e88a9474052)),(308,(aV.triples 15 7 3 15 0x29d014a4d80e4e6c4528e022aa5911d2a80aa4122550e8e02a327104b0e88a9872451c382aa51d01d30d0a2546c032)),(312,(aV.triples 15 6 3 8 0x724050f1c470f1c450f1c0700dc4514cc051078451450051)),(336,(aV.triples 15 7 3 9 0x1e6d03013201874541c3a280e148103143a018e1a44c70d226146d031)),(337,[(4401,13,6),(4400,34,7),(4145,60,2)]),(338,(aV.triples 15 7 3 15 0x79d01d34ea068a74034ae4819e5644d3a8a0e5d11930c8a01972940530e2229474054c3681961a60c70d226546c072)),(340,(aV.triples 15 7 3 21 0xe85072f3781879b80c1b7a06992c074c95818b4700cba2a0a5d15012e8a029744444f2280e40e9152c4301a61a404f0d2265869134c3488961a40ce8da06546c034)),(344,(aV.triples 15 6 3 8 0xd2c030d15070d15030d140702dd0318cc031071031858031)),(1040,[(5168,2,1),(4144,72,5)]),(1041,(aV.triples 13 7 3 9 0x7b1138f1607154c061a488c63d131c7a2610e54c389818911431)),(1042,(aV.triples 13 6 3 9 0xff03298e0ca3c8346f60d1bd8300ac0d1940344510d113434)),(1044,(aV.triples 14 7 3 9 0x5470322d10324a70344a70304a0032e9e032073430e2503401d434)),(1045,(aV.triples 14 6 3 13 0x3ed5343b6863ebc0e0d280e397018d10835a044c9bd818b791342e8067dc04cb3081e225033)),(1048,(aV.triples 15 7 3 9 0x1e010384ce81c53f40459ea062cf5030c60a18c2c4044152822851031)),(1050,(aV.triples 15 7 3 15 0x38460e13fa06494c03cc78c09b3d40d19e8068cf1831678c08c3870441c88680a903c054809a1440cd0a0079c48415)),(1076,[(8242,28,6),(50,29,1),(9234,34,6),(1042,35,2)]),(1104,[(48,71,3),(4112,77,5)]),(1105,(aV.triples 13 7 3 13 0x6b913076e070aac4e0bb018f741318c8070d2c061a588c34b111696221d1c0449d09803a138)),(1106,(aV.triples 13 7 3 13 0x7b9830d670696ac0d03301a762032cc506454c050a9c0a1538122a7021d1c04b1d41a738830)),(1108,(aV.triples 14 7 3 13 0x177030173032f5d0320fd0142e9012ee70142a7010c9b012e70032e72032e72034e72030c70034)),(1109,(aV.triples 14 7 3 16 0x95703173d1346fb0118f51140ee031cc813489e03c29d013c9911269701869501c28c03c881113076038e70132e70033)),(1112,(aV.triples 15 7 3 13 0x6ed030b62818eae40c74220225f10180f680c35b4045a5a0204e803127601893b00e09d80618e0038)),(1114,(aV.triples 15 7 3 16 0x56e8195b260e1bea0241c9818cc841c56300cbaf2026d698112a680a1524072a730268f803cc7601a13a20c49d00674dc03c)),(1136,[(48,1,5)]),(1140,[(50,31,2),(8242,33,7),(52,35,0),(8244,43,1),(8240,43,2)]),(1144,[(56,31,1),(49,35,1),(16433,41,0),(16440,43,1),(16432,43,3)]),(1296,(aV.triples 15 7 3 9 0x289130d40a985a1404046a0609e91318ba818b2140450a2062c39431)),(1297,(aV.triples 13 5 3 5 0xfd130dda982540c7a62624f431)),(1298,(aV.triples 15 7 3 15 0x38b40ca3e2067d7c4346a601a74710521e0268cf193067889a03854d31aa068cad014a3a80971260c7892265c48534)),(1300,(aV.triples 15 7 3 16 0x14a80975fc0c3afa068d2f010e8e80a33cd0c59e6063ce013205489a32940ca938064c9c412c28819b1000cd072265801534)),(1301,(aV.triples 14 6 3 8 0xbee062ded0c622819c20132840067c044cb0089a401534)),(1304,(aV.triples 15 6 3 8 0xb85031185030b4d010b2d011059011451031e49411a39431)),(1332,[(16434,8,5),(51,13,7),(306,14,0),(17426,19,3),(1298,34,6)]),(1360,(aV.triples 15 7 3 13 0x1afd03157c818db740c251222166d010eca01873804c1902023471111a3a80881300c6080262c40031)),(1361,(aV.triples 13 6 3 6 0x3ec440f8031f1c447b8131ee04c1a1011)),(1362,(aV.triples 15 7 3 24 0xf78c18db740cad5a06929913434cc985a064414a20675fc0326f8c09d7824c2360066d540342a4c891524448a9a025d1d014e7009902c04d28e3023471114a38c88d1c404e081063c11113)),(1364,(aV.triples 15 7 3 18 0x15d6063ebd03293a8091874053ae2224d2f010695808f464450a3c060cec032e7009a73804cb1c406288901303b01a51100d1880066019113)),(1368,(aV.triples 15 7 3 8 0x77a8185a840c7462023d1d01008280891300c588006383c030)),(2065,[(8216,76,6)]),(2072,[(8209,80,6)]),(2096,(aV.triples 14 7 3 9 0x136410d3245069247069243065641223cc5223cc50c38452a3a452)),(2097,(aV.triples 14 7 3 21 0x766478d32550d32510ef2451aa641869207869205869203869085a092431090552e8e438a8c87843e51123c05a23cc5823cc5123c85823c45aa3a458a3a411)),(2098,[(3154,15,1),(3152,36,3),(1106,67,4)]),(2100,(aV.triples 14 6 3 8 0x124821e391c3c722878e4308948a5d1904b9e229634412)),(2104,(aV.triples 15 7 3 15 0x1a290454d4863e624518e022d55e91e1a498a1d1a41828062891e91608f88a4478c58a3921c01681450a10a3c4a031)),(2128,(aV.triples 14 7 3 9 0x139830f35870b37010aeb0308e583248b032e5301224d072c35032)),(2129,(aV.triples 14 7 3 15 0xb070316fd03329e07849a038e8e05848c838c89930c8983868987864b038843018a3b011a35132a35831a34878)),(2130,(aV.triples 13 6 3 5 0x3458300ee1c027072c6c0ca9b832)),(2132,(aV.triples 14 6 3 8 0x156024e7c0c94f8184970104d20e4d3404b1a819535052)),(2136,(aV.triples 15 7 3 16 0xb45808953c040a7e06053b038e8d80c64541cb22a0644e8831e48c18d2060e00e20664630310310188168145880067419878)),(2138,(aV.triples 15 6 3 8 0xbcd032d15072ea9033c40831c40033029831a19838409878)),(2168,[(8241,9,2),(51,10,5),(2097,10,6),(8273,11,0),(2129,30,3)]),(2320,[(24592,42,4)]),(2352,(aV.triples 15 7 3 15 0x59980c14418a321c8523042a958094462480e512243169262804895408f88a447c05223e42861c91470e4823872510)),(3088,(aV.triples 14 7 3 9 0xd43030b22030c7b430c7a43005503262a032429832429830e27032)),(3089,(aV.triples 14 7 3 15 0x96a43876b038346038af50330b983887f431c7993067a03164301823d818a3a41842b031429132429831e26431)),(3090,[(6194,10,2),(6192,30,6),(4146,53,0)]),(3092,(aV.triples 14 6 3 8 0x54c060ded0c1bd81837a4300c60651780ca26019629032)),(3096,(aV.triples 15 7 3 21 0x1a87030d43018092d0c533607094a4384a681973c80c71e68238f3011c79208e3c604d9e48638e9c1185701c214404d0a3062851838428c08a1440cf896063c4a038)),(3152,(aV.triples 14 7 3 13 0xf7f03277d032f57030945810b430102ce030274830e51012a39812a3b012626032c20832620032)),(3153,(aV.triples 14 7 3 24 0xd7913276f038f5703174d838d4903333d930b359103020316f9113cf00336d893089a038695911695811697011e8f018274831244838a39818a39112a39912a39013c20132e09813)),(3154,(aV.triples 13 6 3 6 0x5ce043e8032f1e048ba8322ea0c3a9012)),(3156,(aV.triples 14 7 3 8 0x37b030b5d03293d0128a3012e8f01082603262003221a030)),(3160,(aV.triples 15 7 3 18 0x1dda065abb031959808a74c063ab302254f0102a680974660611fc061cea03127441c13a20c71c80658a1013c2b01c21280e1880066c21813)),(4112,[(5200,2,3),(1104,73,4)]),(4113,(aV.triples 13 7 3 9 0x1b2558d148b19510632528c240551480aa08e554188228f0f451)),(4114,(aV.triples 13 7 3 9 0x3a4c540d88a95501512942a74ec52e9d8a18df1418822950d452)),(4115,(aV.triples 13 6 3 13 0x2795525b714750c58d3906bc701c51b06340554af81563c154ce3147385528c116918455)),(4116,(aV.triples 14 6 3 9 0x1fc45458c8a9dc814b392296724508988a48c514a9602942d052)),(4120,(aV.triples 15 6 3 9 0x9f84585944582ec411ce4451ce44508c1451e98411899411858451)),(4124,(aV.triples 15 7 3 15 0x18491614088a9d3c05a48120ae39114b1c80a58e2451c71208a38d0471ba0a509845a84c20ac1611560b00b4c41013)),(4144,[(80,72,3),(1040,76,2)]),(4145,(aV.triples 11 7 3 13 0x1ae5505722c1ad560be0a21e9518cc2c24706123a3091d1148e886450469f2a14f158)),(4146,(aV.triples 12 7 3 13 0x3dcc50771150dbc540fd04bb9c12cdd05327c10a8f0521e05487a1521e85287a1419e052)),(4147,(aV.triples 12 7 3 16 0x54f1454f552cf94483e851cef045b4152a9e1682541549016aa351448f0612341a8814569e8588785521e055)),(4148,(aV.triples 14 7 3 13 0x17645016a452f504528d4052ec4054cc6054c9c412c9e412c9e414c9e410c88414e8205287a050)),(4152,(aV.triples 15 7 3 13 0x6ec4507622289ae11464208225d8418eea20c15b10452388214f8051a7e028d3f01629f80a0cf0058)),(4156,(aV.triples 15 7 3 16 0x37222a1b491633b8829db24186d102c36301532f082a56a411c9e20964e106a27482b50805ae8202953e81469f00ab4dc05a)),(4178,[(2132,30,3),(84,31,5),(6164,35,7),(4116,37,3)]),(4208,[(80,2,0)]),(4210,[(84,33,5),(2132,34,0),(82,36,1),(2130,44,0),(2128,44,1)]),(4216,[(88,33,4),(81,36,2),(16465,41,4),(16472,44,0),(16464,44,4)]),(4368,(aV.triples 15 7 3 9 0x1a88550f3caa869f1040c688a15d85512ba22891d10460b08a3039451)),(4369,[(5201,6,4),(1361,8,3),(1105,11,4),(1360,28,6),(5456,32,7)]),(4370,(aV.triples 15 7 3 16 0x14a20a65f31432f88a491cc10c8a20943c05531c38a38e0c51a5e22a12b015394a029098552c3022af120155070aa8c01552)),(4371,(aV.triples 13 6 3 8 0xff314739c51889154141540501568055460154901552)),(4372,(aV.triples 15 7 3 15 0x28b1153bb08ab97d0520a2029645404b9c02a58e2550c702a9636554b9a88a54b4412a3620a3109145880aa8c41152)),(4376,(aV.triples 15 6 3 8 0xf84451384450d5441091c411858451c40411641411c31451)),(4400,(aV.triples 15 7 3 13 0x30445157c228cb91140500a20a644108d202843c05408e0823468511a36208a1701440a02a3c48051)),(4401,(aV.triples 11 7 3 6 0x2400a31dd10c8a88c3c5461e2a047411)),(4402,(aV.triples 15 7 3 18 0x15d18a2abc45473220a387104bae0a2892485048e6082463047220a25cfc0548780a943c05519e10a288841503e429115014b8900aa818515)),(4404,(aV.triples 15 7 3 24 0x17d228cb91151d54aa0aa0552f4e22969e9440ca08aa20c0546f50a867690573600aa16c052c9d28a64e14532788299144128780aa230054a8d4823468512a35288d1a10540a40a3810515)),(4408,(aV.triples 15 7 3 8 0xb7a2280a61146460823914410876208b1701478900a344c050)),(4434,[(16468,10,1),(85,14,7),(340,15,0),(20500,20,7),(4372,35,7)]),(5137,[(1304,34,6),(4376,35,7),(1048,39,6),(4120,41,1)]),(5168,[(1040,4,2)]),(5169,(aV.triples 11 6 3 5 0xd7c1837d1017d1177518f2411)),(5172,[(1042,37,0),(9234,38,5),(1044,46,2),(9236,47,0),(9232,48,2)]),(5200,[(4112,4,7)]),(5201,(aV.triples 13 6 3 5 0x3df01877c4415f111d74463cd011)),(5202,(aV.triples 13 6 3 5 0x1e181057e04add01233c0504f814)),(5392,[(17425,13,5),(20497,14,5),(17424,19,3),(20496,20,7)]),(5394,(aV.triples 15 7 3 5 0xa84414e8e80962730428ea028474412)),(5396,(aV.triples 15 7 3 5 0xa95012c8a20a32dc04190a02946c412)),(5424,[(17425,13,5),(1041,15,6),(1297,15,7),(17424,19,3),(1296,79,6)]),(5428,(aV.triples 15 7 3 11 0x6b1104b3d082a17a510e6620a632144b0f4a2346a415a352089069450830a2b810514)),(5456,[(20497,14,5),(4113,18,0),(4369,18,2),(20496,20,7),(4368,80,5)]),(5458,(aV.triples 15 7 3 11 0xb3405141202697991026a8090344450123223471813a38c08b066449832227c11112)),(6160,(aV.triples 14 7 3 9 0xd44c50925c50326050f06450cd0c5268645266145284c45202a052)),(6161,(aV.triples 14 7 3 16 0xb4605848cc18a86550a8645187a15067a051c71552c7055286845aa66458e48c58646418643018a3441a82cc51601c51)),(6162,[(5202,6,4),(3154,8,3),(1106,19,4),(3152,28,6),(7248,45,1)]),(6163,(aV.triples 13 6 3 8 0xff154b39552ea91689cc1827106982c5860314401c51)),(6164,(aV.triples 14 6 3 8 0xd648a4ec9142d502837e0528988a508014990829021452)),(6168,(aV.triples 15 6 3 15 0x5a845a392458b0b411b024116f30112e8c11ce4c50ce0c514e1c51eba4518b2051e4a058644452640c58641c11)),(6192,(aV.triples 14 7 3 13 0x58245277c452b724505248507220500f241048cc10052412238c12a34412028052e24852e26052)),(6193,(aV.triples 14 7 3 18 0x774552156458922058902051eac8586a241809651048cc1148cc18c8851287a150878152678851c5005ae3e51163a411a3441a41485a)),(6194,(aV.triples 12 7 2 6 0x3868253485091e0948f0433d0a40a052)),(6196,(aV.triples 14 7 3 8 0x97a45032c45251805267a05007a052252412a34412636410)),(6200,(aV.triples 15 7 3 24 0x37e2295b891605b98a06a0c51151228f941168c990a1e2041ad0d20c0753041b480b458a41148c60c53f21629f10b14fa058679028c3630448e8825c4c052e24428f13214b8900b580885a)),(6224,[(8274,9,7),(8272,11,0),(12306,14,5),(12304,16,3)]),(6225,(aV.triples 14 7 3 5 0x726058e8f011a3b01822e15002a051)),(6232,[(8273,9,7),(12312,20,7),(28688,22,3),(8280,30,3),(12305,86,5)]),(6256,[(8274,9,7),(8272,11,0),(82,14,7),(2130,15,0),(2128,73,1)]),(6264,(aV.triples 15 7 3 11 0x6948145b900b4164850e3a42901a81628c10a3c4c05ae2602940921620410b5808858)),(6416,(aV.triples 15 7 3 13 0x16d4c50b492a879e154acce020a64412924628b9081452398210f215086222921891460638a3031552)),(6417,(aV.triples 14 6 3 8 0x1ec2a0e69543c1228e7e051ce0aa49c554a16628801c51)),(6418,(aV.triples 15 6 3 8 0xfccc1036c452554c50344412ce0c51cd9c51898552401552)),(6448,(aV.triples 15 7 3 16 0xf482a92a094414c8824e50c5172642839081451390a4c7241123a60811c30468d0a25c5a51122a02901485400a02a5c48851)),(7185,(aV.triples 14 6 3 5 0x78d818686031cf30631e20d33a418)),(7248,(aV.triples 14 7 3 5 0xb35810a69812069012643010a3b012)),(7249,(aV.triples 14 7 3 11 0xb3b0183110134bd91006991224b011049818a39113a39112a15911a15813e09811)),(8209,[(2072,79,6)]),(8216,[(2065,71,3)]),(8240,(aV.triples 14 7 3 9 0x336450136470530c10ee0c506e2454288c5445847464cc14c38454)),(8241,(aV.triples 14 7 3 15 0xd00455100c51498858696058094878e8e550e8e458c8883888a478040c58a38554a3a451a3a078438c18a34c11)),(8242,(aV.triples 12 6 3 8 0xb660a297150cb8a0e3c106d23a7510531c8a94e434)),(8244,[(9300,14,5),(1108,14,6),(1140,22,1),(9328,30,5),(9296,35,7)]),(8248,(aV.triples 15 7 3 16 0x340608e4f30402598a0128c58e8e23a74711532218314fa051c5122891e91600f08aa460c51030428f120157081063422478)),(8252,(aV.triples 15 6 3 8 0x9c4454f1c4742c045505a05105805562a451a22458e0a478)),(8272,(aV.triples 14 7 3 9 0xf35810131830c95870c95850a59814a43034a43030c35034a35834)),(8273,(aV.triples 14 7 3 21 0x565878131930131910ce9831ca9818c9a078c94878c94838c94858c9603ce89851e89134c89858c41911a4003ca43038a43031a42038a4103ca35838a35811)),(8274,(aV.triples 13 6 3 8 0xf1604345870d160c3458504940d0a1834c740521d814)),(8276,[(12340,16,5),(12336,37,6),(4148,67,4)]),(8280,(aV.triples 15 7 3 15 0x7a26044ce30a2661831ae481e45e61e325e061911818a75818d2060e290a069483038a34c2c41680c7081062c40851)),(8312,[(2097,8,6),(2129,12,2),(85,12,5),(8273,12,6),(8241,28,6)]),(8464,[(18448,40,1)]),(8528,(aV.triples 15 7 3 15 0x797214244606321e0346f089a2786447a580e9d29851c9781874464c290a069484034a4301861a60c70d3023869910)),(9232,(aV.triples 14 7 3 9 0x147030b23430b1c830ef5830ccf03407d834e61434055034820834)),(9233,(aV.triples 14 7 3 16 0x34083869701847d93047d831679534679134e70930c70831a6903ca65838c53038645818a3901c238c1842b031c03431)),(9234,(aV.triples 13 6 3 8 0x3560d3d38305420c3428340ac0d3954340500d392434)),(9236,(aV.triples 14 6 3 5 0x3b74306f60601540d39381a11d434)),(9237,(aV.triples 14 6 3 8 0xbea268de54d0b081e34301868203942c0e301818903431)),(9240,(aV.triples 15 6 3 15 0xda903c191838b01811afb0114f9c116f70306f3031ce0c118e3431aa9831e98831e4d034e4b038e4b411640838)),(9264,[(2100,8,3),(2096,8,6),(3092,13,5),(3088,14,1)]),(9265,[(2097,8,4),(2352,8,7),(3096,13,5),(3089,34,6),(2104,71,7)]),(9272,[(2097,8,3),(3096,19,3),(19472,19,6),(2104,28,6),(3089,86,3)]),(9296,(aV.triples 14 7 3 13 0x98183497d034361830d1e03071c83070181069701025d814643014a39014820034622034620834)),(9297,(aV.triples 14 7 3 18 0x975134d4d83891c8382f08318ad818ca203829d910697011697018e8d114e70930e70134c72031e4803c449911c45811a3901c21603c)),(9298,(aV.triples 13 7 3 8 0x57b06125c0d1c601a142834c71060cbe0528e80a11b810)),(9300,(aV.triples 14 7 3 6 0x30d014aca030697014697010c72034820034)),(9304,(aV.triples 15 7 3 24 0x37e81a6b5c0c0d830702b3031d54c18a9640f2c7c06062901cf0cc0c375c04332807858981169580c13b80e09d40704e8838c70418b36c04590a028c44034621018b1180d188007900a03c)),(9328,[(2100,8,3),(2096,8,6),(52,13,7),(8244,14,0),(8240,71,5)]),(9336,(aV.triples 15 7 3 11 0x59420c6b7007855e030e3701a71820e28a4062c4403c62201a00980e004407900a038)),(9488,(aV.triples 15 7 3 13 0x12d7030744c986a044d2cda029e5cc10b21818b8e20c5a5e021ce0930c6281a21260c4876862439534)),(9489,(aV.triples 14 6 3 8 0xfd1260e664c1bc89a6758314e90631c54d115818903431)),(9492,(aV.triples 15 6 3 8 0xfcf01076d034f670309550146f30310e34310a9134801534)),(9552,(aV.triples 15 7 3 16 0x95089a2a46442cda029253031f1f01838e20c712c069889811643808320c0468e2229c59911a2201a41024c2080268c42031)),(12304,(aV.triples 14 7 3 9 0xf3cc50924850481c5048185084c454a2c85482e45482e450620c54)),(12305,(aV.triples 14 7 3 15 0xb69858568c58f44858ef8455eb6458482550c70851671c51a42418238c18a3581882cc5182c55482e451621851)),(12306,(aV.triples 13 6 3 8 0xf3a14339c50ce314339850cab1502a0544a215318454)),(12308,[(9300,11,4),(9296,32,2),(1108,53,0)]),(12312,(aV.triples 15 7 3 21 0x1e7cc50f3e42818e71453218b1d39858e9e22a740d045a010a2901c11480608a40604520482b8e1851c5a42c41610560b48a305a45882d208c1611558818a2c40858)),(12336,(aV.triples 14 7 3 13 0x380c5497c454354c50142410d3cc10ad4850a7e05064c414a36414a34c1463085402e054e24054)),(12337,(aV.triples 14 7 3 24 0xd78554570c58354c51d5245875045513e550532510d04851af8055cec515ada15089885848e51148e41148cc11c88c18a7e051a3e058a36418a34514a36514a3441502c154c0a415)),(12338,(aV.triples 12 7 3 8 0xf7714258454b3d052abc14c8b0420c854e2415006850)),(12340,(aV.triples 14 6 3 6 0x26f2087cc054d148295f8152bf02834c414)),(12344,(aV.triples 15 7 3 18 0x25d88a86b8c51558608f6e306328482393cc10c9e20a6449062a190a0108851a7d02c53e81459e80a9c90415c3242c21821638900ab81a415)),(13329,(aV.triples 14 6 3 5 0x68a41849603012407322c0c138c18)),(13360,[(3092,13,5),(3088,14,1),(1044,25,6),(9236,26,4),(9232,76,2)]),(13361,(aV.triples 14 7 3 11 0x738c181104150be510c66514a44c11c3e418a34515a34514816511816415c0a411)),(16402,[(276,73,1)]),(16404,[(274,71,5)]),(16432,(aV.triples 15 7 3 9 0x66c450d322383900542b80aa05c4458c8c2ac02e11e08f08b0058158)),(16433,(aV.triples 11 6 3 8 0xd8158d2558b2550ef150cbc786805827c58a7078)),(16434,(aV.triples 15 7 3 15 0x28611693e0aa4d485142a620a24814d3a398a1d1c45467809a23d11d18f0aa9470c58a3a22951d10d18a02a9c48152)),(16436,(aV.triples 15 7 3 16 0xb240a964f1049244aa0920554e8d23c74691629f42a0cf01546502a952614491188a5c7845ac3a22a51a106a080265424474)),(16440,(aV.triples 15 6 3 5 0xf1c450b1c4702b0478278458a74458)),(16444,(aV.triples 15 6 3 8 0x9c2458f1a4784d845a69c41269841ae2c452a24454e1c474)),(16464,(aV.triples 15 7 3 9 0x27503013283838e04c33922605bd038a8889c22e41e2902071840138)),(16465,(aV.triples 13 6 3 8 0x9804e0cd1381344c1c01308a41e2a10382700e29a078)),(16466,(aV.triples 15 7 3 16 0xb2409a1534050a33260519132c88c3c64460e09d12618e0132a5c89a12a445112207888d034a3880e61b40c80a02a941d072)),(16468,(aV.triples 15 7 3 15 0x8640f13b2268141112c9e809146454b22e061915032c700a953941cb90226546b038a3681a51b414a8b0264c40134)),(16472,(aV.triples 15 6 3 5 0xd35070d15030099078a81038a6d038)),(16474,(aV.triples 15 6 3 8 0xbc9838d118784d903cea5014ea101cc2d034a1d03281d072)),(16496,[(312,8,3),(304,8,4),(344,9,7),(336,10,0)]),(16498,[(306,8,6),(2352,8,7),(340,9,7),(338,30,3),(308,72,1)]),(16500,[(306,8,3),(340,11,0),(8528,11,1),(308,28,6),(338,73,7)]),(17424,(aV.triples 15 7 3 9 0x1a81110b2089825254c1292a210b111805681c02b40c10a2071c49138)),(17425,(aV.triples 13 5 3 8 0xde8883f54c1fa260fd510ba81c47c4e0be03115118)),(17426,(aV.triples 15 7 3 21 0x1641930b20c8878c54d2312264d6c434aa888a25214d12902689485144a601e63c544b1e3070cf1514854c8902a00f015a0680ad03205601a02a40f3892269c49112)),(17428,(aV.triples 15 7 3 15 0x1a44449d12a25a41132af481e253c0c19e22284f5032270a9a02a44d01560700ad03484e0197125452080264c40512)),(17432,[(20536,21,0),(20528,41,2),(4152,64,5)]),(17460,[(306,8,4),(1298,24,4),(1050,25,6),(17426,26,4),(16434,28,6)]),(17488,(aV.triples 15 7 3 13 0x1701138b7c81c0b044c3478061638130f088881534040192231ca5018a3880c61000e1888070c40138)),(17489,(aV.triples 13 7 3 8 0x17a261ed40e04701c55a138c70260ccc4628e80c70d110)),(17490,(aV.triples 15 7 3 18 0x2dd307169913412009a76804cbaf32211691142a68091534053a3303190403427449813a20e31c80654d1912c6088951c407107007840c03c)),(17492,(aV.triples 15 7 3 24 0x17d81c6b740ca5b22642c1134d5881e397c0c1c7c06162911411780848240733240781691122a680a73980d39c8069ce0134c70099728c06292a024c4403262101c31180e188007900c03c)),(17496,(aV.triples 15 6 3 6 0x5d101879403034d01834d010ce4038c40038)),(17520,[(312,8,3),(304,8,4),(56,10,5),(16440,10,6),(16432,71,3)]),(17524,(aV.triples 15 7 3 11 0x4a004c834007855e030a5009a71b00ca8ac070c4203c62101c20580d102807900c034)),(18448,[(8464,21,4)]),(18512,(aV.triples 15 7 3 13 0x1683018f3b81819c64c3cd30702650325210a858e04c8a9e0204e893004e83902661e3116071441132)),(18514,(aV.triples 15 6 3 8 0xd88930551930d118384e81320e9132ae1878c6d03281d072)),(18520,(aV.triples 15 6 3 8 0x1ef01018f030953018d33038d15032715072a81838409878)),(19472,(aV.triples 15 7 3 15 0x290944142a0656060382d4c1c06a644b2948719495124a781863c64c01560700aa03805701821444c90a2224851910)),(19536,(aV.triples 15 7 3 16 0x9668194ae60e2d6322168301832301858e04cb182225ca7010e52809226644a8e303084a038c2049861020e1888064836038)),(20496,(aV.triples 15 7 3 9 0x1e785109242a874e5543a72a21c9851884e22c42711420b08b0c40558)),(20497,(aV.triples 13 6 3 8 0x50144339550ce1543395108d116022558a8106316518)),(20498,(aV.triples 15 7 3 15 0x5a45450d20a28250554ef822d74f31412188a98e0512e6caa902b0152130aa5098c5884e2290140553892228c41512)),(20500,(aV.triples 15 7 3 21 0x124a55092528858c5549310aa856d0524a028974e454ba702a5d39112e9e02d24054512048b18e1512c5928a426016a1388a509c45484e0294261169880aa4c40514)),(20504,[(17496,19,4),(17488,39,7),(1112,60,2)]),(20528,(aV.triples 15 7 3 13 0xf00558b7c22c3ae15414980a0648150b0828864f1042980a30c9c418a3420c01601638980b1c48158)),(20529,(aV.triples 11 7 3 8 0xd76a87b7163c80b196958678a81334628d830c3510)),(20530,(aV.triples 15 7 3 24 0xf7862c3b81551d70aa42bc454f5822d0973141c890a1228512d1260877e1069b410b4d50514c9e20943d214a1e80a50f01526780aa3263061108829c4c054e2442c71321638900b580c05a)),(20532,(aV.triples 15 7 3 18 0x2dd48b1ea0552d240a976605532f4a20968512c9e20a64f104b224831904052a7d0a853e81619e80a90d251486028a51a10690700b400c05a)),(20536,(aV.triples 15 6 3 6 0xfb841879c050d3c418d3c4106f4058058058)),(20562,(aV.triples 15 5 3 5 0x3f4054baa0283440736088a050154)),(20592,[(344,9,7),(336,10,0),(88,12,5),(16472,12,6),(16464,72,3)]),(20594,(aV.triples 15 7 3 11 0x7a00553b500b41648504540a971d01528c90b1c4885ae2442c405214a0280b580c052)),(24592,[(2320,22,6)]),(24624,(aV.triples 15 7 3 13 0x1a78c1893662829a95404d48b1a644543240aa28e24c32798214fa15025a23a12c91e18e18b0450554)),(24628,(aV.triples 15 6 3 8 0xd8a150f62550f1a458cf8154af05544f2478c74454e1c474)),(24632,(aV.triples 15 6 3 8 0xfd4c1018cc50340c18f1c454b18c5891447427a458e0a478)),(28688,(aV.triples 15 7 3 15 0x28e64404288a89e48586d522c06a9453aa30b1d51514e9e62824095421318b109885884e42841615520b0a2905a510)),(28720,(aV.triples 15 7 3 16 0xf6622a2b09161d64a21a78c18f264281920552180a28c9cc1064e20a62494528d483086085802d0a801681638980a8834858))
]
def cZy (u:Nat):List (Nat × Nat × Nat):=
  ((eAc.find? (fun k=>k.1 == u)).map Prod.snd).getD []
def a8j (p:Nat × Nat) (t:Nat × Nat × Nat):Bool:=
  match aAr[t.2.1]? with
  | none=>false
  | some rows=>
    match (rows ())[t.2.2]? with
    | none=>false
    | some r=>r.coeff.pairs.contains p
lemma bwB {p:Nat × Nat} {t:Nat × Nat × Nat}
    (h:a8j p t=true):p∈ahY.flatMap (fun r=>r.coeff.pairs):=by
  unfold a8j at h
  cases a:aAr[t.2.1]? with
  | none=>simp [a] at h
  | some rows=>
    cases b: (rows ())[t.2.2]? with
    | none=>simp [a,b] at h
    | some r=>
      have hr:r∈(aAr.map (fun p=>p ())).flatten:=
        List.mem_flatten_of_mem (List.mem_map.mpr ⟨rows,ZB a,rfl⟩) (ZB b)
      rw [dPo] at hr
      exact List.mem_flatMap.mpr ⟨r,hr,List.contains_iff_mem.mp (by simpa [a,b] using h)⟩
def e8Z (u v:Nat):Bool:=
  axt.contains (u,v) ||
    (cZy u).any (fun t=>(t.1 == v) && a8j (u,v) t)
lemma dWi {u v:Nat} (h:e8Z u v=true) :
    (u,v)∈cXu:=by
  have eq:Bool.or (axt.contains (u,v))
      ((cZy u).any (fun t=>(t.1 == v) && a8j (u,v) t))=true:=h
  rw [Bool.or_eq_true] at eq
  apply List.mem_append.mpr
  rcases eq with a | a
  · exact Or.inr (List.contains_iff_mem.mp a)
  · obtain ⟨tag,_,good⟩ :=List.any_eq_true.mp a
    exact Or.inl (bwB (Bool.and_eq_true_iff.mp good).2)
def aN9:List Nat:=aV.unpack 15 609 0x7030e02180e301a6030c03180530085231a461484a908d210a0e541c28295051a0a140e281a5032a06340c280c5014a02540468084c509821216242948509031204a40846518ca11852308c61088e911c222c445488a511462284434886310c220c441488251046208439086310c4618842d285a10ad2158429885290a4a148c29084a509461284234846308c210cc2188429084a108c21083210462088c11081a9034a06840b4816502c204c409481250246048407480e501c202d405880a9014a028c050807900e201a4032806300c200e401a8033006200a401280230041a18b4306824d045a0830b26160c249848b0906070c0d181930316060c06180a30126022c0415482a105128a24944828145024a041348a6904c30984530825504a28944528824d249a09249248a49048f091c122c245448a491452282438486290c120c241548289049208a41045708ac114c229445248a451482238446288c110c22144424884510821504228844508820d841a4834105c20b24160826104b209441248245048207840e481c102c205440a48145028203c407080d101920314060807100c2016402a8051009201140207144e281c1438227040d489a9034306844d08193032246444c8818b431606250c48989030f061c0c2c185130a060e0c1a1832306260c0c0c181430266048c0898102d205940b1816102aa45540a9a15302a285448a8814d029605240a38145228a25140a1a143128605050a09141128204e489c8133826604c60989131025a04ac09491291252049c09281238246248c090c1212242248408ca1192232045608a91150227044d089911312260446088a11132224444488810f021a042d085910b021284248848909020f041c8838105820a44144828103c207040d08199032206240c080e10182028404c8091011202033506680c941922324062c0c5418a431446280c18182830486088c1015b02b4054c0a9415242a445480a5814a2294050c0a141424284450809301224244448808d811a8234045c08b41160226044b089411242244448087810e821c042d085810a821484288850107020d041908311060206840c08161028204c409081110201e503c807580ea01c6038a07100da01ac034a06910d2019c032c06510ca018c030c06140c2218402ca05920b2015602aa05520aa2154029c05340a60146028a85140a24144428804f009a8134826804b009281248248849008f011d0238045a08b0115422a045208a2114021c0434086210c020d0418082a1050209041108200e601ca039207220e401ac035206a00ce019a033006320c6018a031206220c4017802d805a40b4015c02b405600a6414c029605280a48148829004e00960129025104a008e011a02310460086410c0216042808481088210033006500c90191032005600aa015202a2054009c0134026404c409801190230045408a01130224044408800f001b0035006900d0017002d005900b00132026004b009401240244048007800e801c8038005a00b0015402a005200a2014001e0038006800cc01900310060007000d00190030005800a8014002600480088010
def DH (u:Nat):Bool:=
  (abO aN9 656 0 5 u).all (fun v=>e8Z u v)
lemma d87 :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=>kN.testBit u && u.testBit 4)=aN9:=XJ
lemma bKx {u:Nat} (hc:n8.testBit u=true)
    (ht:kN.testBit u=true) (hu:u.testBit 4=true):u∈aN9:=by
  rw [← d87]
  exact List.mem_filter.mpr ⟨a5D hc,by simp [ht,hu]⟩
end aY
end
section
end
section

end
section
end
section
open bY eD eW d5
open cP bF BK
namespace BK.eIz
def data:Data:= ⟨515,1042,[[0,0,0],[0,0,2],[0,1,1],[0,5,0],[1,0,0],[1,1,1],[1,5,0],[2,2,0],[2,2,2],[2,3,3],[2,4,2],[3,2,2],[3,3,3],[3,4,2],[4,2,4],[4,4,4],[5,0,5],[5,5,5]],5905⟩
def need:Need:= .req (.edge 0 1 8)
def picks:List (Fin data.pts.length × dD.Col):= [(⟨6,XJ⟩,2)]
def extra:Option bF.Clause:=some (Br data picks)
def clauses:rF:=(P8.tree .value .join 10 4 9 0x8d8919114b61ccd66dfb41495204d9bf6a498a2bf69710a19474c0488089fc5716c4309a09ec10a791fa51c84e49d9418ae13520c66b26ceb36c3b0661b89a99ac1b26ceb36c398698c099b36c3b0666a8ca6c947212f262fe29241cc44adec8ae1f84e077ed84a5ec8b621856097f590345b10c2afebe2c24a49c969377b22d8ae2187e1584dfd7ee47d9df1618909f276c54623e719af1018e13561e311b2fc9b850c4648e97a4cc24632cb329c8f0ee08611581cb02113324b12948d0e60660d623bf8621e4448b8d222bf4620c7717c530bdf0610b7b4722109781d975dcd72dc16fdb56ce4f03b6e9ba2e7b8ee2b86ddb73420a41de076dd975dd37458f08e442027299a54bb481fe7199653bb08384c9295d640fb1fa40c86923374c5285d241b66193ee8207b9824eb9c61ea5f936e618bd265ca30f12e495718c3bc7996e49b886364b52448570943acd72cc8f20dc050e9354b1234816f946895a448fadd28728e71da67956438f6dc286b11db430e11a4456c8c37d6867d9d66d936458f61d8560e8b430ec2b06bfafac1b6374fd3c59e31f677b3861ae7c9dacd186a9ca6cb24638cd7640c344698d91c6709aac718cd304b56190334cb2fcb3611032cc92f4b160906297256afc818e324c32dcab5f10b48e441867e18841827e18443188420bd17e314c61f08710e441725e0e4416e470e442307220b316aa327045193020af5212e20ad5311a228c8d10548ab1622ec678f95391822908c1052a5c8d1051a608c1132458827d36448827450a4089113844082652a440825d2244089721841262544da60851134420823d2442082352e410898204411222d324c12e4990992609723c810a8a2248821081068d9f44464f8207f10221c48a4a78111b3b881ed193b081e51b39089a9c040ea959b840e61dd2336888d9b040de989ac40da8b9a84524d020690d61c51f33889c99840ca8c99840c68b99444d4c8205f0c29898c4444c6205b4acc4205942cc4224661102a8570ba19c3ea066110cd32cc931cc530c1c7051464c0204f4d4be228e5c1025a065b102484d464b4222e591022a5e581021a165611032a880fc208474e4a8229e53101da2653101ca6a52112b28080d41ba464f113727080c53526880bd112608a392840560b41983d48492222a481013a4e441012a3e431131208808411a5e40111f1e88075391d8806d331c88848e4402e0640fa923511471a0804d0d1788045391488a488c401a03d471108a78744012a6870400e8285c4074400c0280b02a0a4298a7).1
def hints:Array (wC data):= #[
  .require (.req (.edge 0 1 12)),
  .low (zLP 0 4 0),
  .low (zLP 1 3 2),
  .low (zLP 1 4 2),
  .low (zLP 2 3 2),
  .low (zLP 2 4 2),
  .low (zLP 3 4 1),
  .low (zLP 4 4 0),
  .low (zLP 5 3 2),
  .low (zLP 5 4 2),
  .low (zLP 6 2 0),
  .low (zLP 6 2 1),
  .low (zLP 6 4 1),
  .low (zLP 7 0 1),
  .low (zLP 7 3 1),
  .low (zLP 7 4 1),
  .low (zLP 8 0 1),
  .low (zLP 8 1 1),
  .low (zLP 8 5 0),
  .low (zLP 9 0 1),
  .low (zLP 9 1 2),
  .low (zLP 9 3 0),
  .low (zLP 9 4 1),
  .low (zLP 9 5 1),
  .low (zLP 10 0 1),
  .low (zLP 10 1 1),
  .low (zLP 10 3 1),
  .low (zLP 10 4 0),
  .low (zLP 10 4 2),
  .low (zLP 10 5 1),
  .low (zLP 11 0 0),
  .low (zLP 11 1 0),
  .low (zLP 11 3 1),
  .low (zLP 11 4 0),
  .low (zLP 11 5 0),
  .low (zLP 12 0 0),
  .low (zLP 12 1 2),
  .low (zLP 12 4 1),
  .low (zLP 12 5 0),
  .low (.project 13),
  .low (zLP 13 0 0),
  .low (zLP 13 0 1),
  .low (zLP 13 1 0),
  .low (zLP 13 1 1),
  .low (zLP 13 2 0),
  .low (zLP 13 2 1),
  .low (zLP 13 3 1),
  .low (zLP 13 4 0),
  .low (zLP 13 5 0),
  .low (zLP 13 5 1),
  .low (zLP 14 0 1),
  .low (zLP 14 1 2),
  .low (zLP 14 3 0),
  .low (zLP 14 4 1),
  .low (zLP 14 5 0),
  .low (zLP 15 0 1),
  .low (zLP 15 1 1),
  .low (zLP 15 3 1),
  .low (zLP 15 5 0),
  .low (zLP 16 3 0),
  .low (zLP 16 4 0),
  .low (zLP 16 5 1),
  .low (zLP 17 3 0),
  .low (zLP 17 4 0),
  .forbidden 0 [5,9,10,11],
  .forbidden 1 [1,9,10,11],
  .forbidden 1 [5,9,10,11],
  .low (zNR 0 1 2 10),
  .low (zNR 0 1 3 9),
  .low (zNR 0 1 5 4),
  .low (zNR 0 1 5 12),
  .low (zNR 0 1 6 10),
  .low (zNR 0 1 7 9),
  .low (zNR 0 1 9 3),
  .low (zNR 0 1 9 7),
  .low (zNR 0 1 9 14),
  .low (zNR 0 1 10 2),
  .low (zNR 0 1 10 13),
  .low (zNR 0 1 12 11),
  .low (zNR 0 1 13 10),
  .low (zNR 0 1 14 9),
  .low (zNR 0 2 13 7),
  .low (zNR 0 2 13 10),
  .low (zNR 0 2 14 6),
  .low (zNR 0 2 14 9),
  .low (zNR 1 2 9 7),
  .low (zNR 1 2 10 6),
  .low (zNR 1 2 14 6),
  .twoFoot ⟨6,XJ⟩ ⟨8,XJ⟩ 2 3,
  .twoFoot ⟨6,XJ⟩ ⟨8,XJ⟩ 2 4,
  .twoFoot ⟨6,XJ⟩ ⟨12,XJ⟩ 2 3,
  .twoFoot ⟨6,XJ⟩ ⟨15,XJ⟩ 2 4,
  .twoFoot ⟨7,XJ⟩ ⟨13,XJ⟩ 1 2,
  .twoFoot ⟨7,XJ⟩ ⟨13,XJ⟩ 5 2,
  .twoFoot ⟨13,XJ⟩ ⟨17,XJ⟩ 0 5,
  .twoFoot ⟨13,XJ⟩ ⟨17,XJ⟩ 1 5,
  .low (zMP 6 2 0),
  .low (zMW 0 3 0),
  .low (zMW 0 3 1),
  .low (zMW 0 3 3),
  .low (zMW 0 3 4),
  .low (zMW 0 3 5),
  .low (zMW 0 4 3),
  .low (zMW 0 4 4),
  .low (zMW 0 4 5),
  .low (zMW 0 5 3),
  .low (zMW 0 5 4),
  .low (zMW 0 5 5),
  .low (zBC 0 8 4 1 2),
  .low (zBC 0 56 7 1 2),
  .low (zMW 1 1 3),
  .low (zMW 1 1 4),
  .low (zMW 1 2 0),
  .low (zMW 1 2 1),
  .low (zMW 1 2 3),
  .low (zMW 1 2 4),
  .low (zMW 1 2 5),
  .low (zMW 1 3 0),
  .low (zMW 1 3 1),
  .low (zMW 1 3 3),
  .low (zMW 1 3 4),
  .low (zMW 1 3 5),
  .low (zMW 1 4 0),
  .low (zMW 1 4 1),
  .low (zMW 1 4 3),
  .low (zMW 1 4 4),
  .low (zMW 1 4 5),
  .low (zMP 6 2 1),
  .low (zBC 1 16 4 5 2),
  .low (zBC 1 28 28 5 2),
  .low (zBC 1 30 39 5 2),
  .low (zMP 6 2 2),
  .low (zMW 2 0 4),
  .low (zMW 2 1 3),
  .low (zMW 2 1 4),
  .low (zMW 2 2 3),
  .low (zMP 11 3 2),
  .low (zMW 2 2 4),
  .low (zMW 2 3 3),
  .low (zMW 2 3 4),
  .low (zMW 2 4 3),
  .low (zMW 2 4 4),
  .low (zMW 2 5 3),
  .low (zMW 2 5 4),
  .low (zBC 2 58 39 0 2),
  .low (zBC 2 59 47 2 3),
  .low (zBC 2 62 47 0 2),
  .low (zBC 2 62 55 0 2),
  .picked
]
lemma cover:wP data:=by unfold wP; decide +kernel
lemma e0w:need.checked data (Qv data picks)=true:=XJ
lemma e8Y :
    ∀ i:Fin 149,(hints[i.val]?.getD .picked).checked extra (clauses.clause i.val)=true:=by
  decide +kernel
def eBE:List nO:=(P8.grid 7 10 8 0x22176ab630c285 0xbcca084b2139161648e02d33070a600c3a25073224081a004110851b5910d4d61ad9e10d30178fc0a103264c31a99c1a1920fcfa0f0ee0e8e40d8d81511a0094d21c3924e07215fa020680104425d462321e1998e18d82191840d0d40bcca084b20e4e00b8c8094be068a40f4f01a59a19586139161193411524080b00f8f80ecec0c0cc098c0088b420ded1816916ce2168bc1608c02d33029091552e145182507319c6c614615f02f328212c8252f8625f82a3101f2b0232d81e2a84e458464d0242e04742843408605a40b4cc0a42497518984c4941cc6417cfc1b59f1998e09cc5191840d0d40bcca084b20e4e00b8c8094be0f4f013916119341152419d901816916ce202d33029090d4d60b4c6250730001d1ac5f3105e3086b3f46d67c6663864610343502f328212c8393802e320252f83d3c06a67068648676404e458464d045490353582d3183f3e83c3b83a39036360605a45b3880b4cc0a424564c053468941cc000742702068010441b8091a80511886).map fun r=>e9 r.tail (r.headD 0)
lemma euC:oX clauses [] 149 eBE=true:=XJ
def eBF:List nO:=(P8.grid 8 10 8 0x2f17136d37219f55 0xfcfa0f0ee14d1a26d472762d28dfb2362022a1223a2a1a59a195860d4d60549816ce2168bc0f8f80ecec0c0cc098c0088b427d30279102507323c2e3209760c464d09651c202c05a2f00a424a16cca04b8a2520941cc6323a2a22a120f8f80ecec05498168bc1451827910250732683f3e83c3b85446802534870e49381c908b48e8a83e3e03b3b0524601c53c7d29c82764726f8737008c8787c7588b85078730343502f328212c8393802e320252f81a290162688d8808a848777284e458464d0202c00e2006f6d0353580f20815260837b47f7845b3885a2f059238582300b4cc0a424a04b8957f0091a8051189f4c09e440941cc8f0f8f80ecec149182714f24a0922e142762b094be0589a23e2c2362022a1211934255fc0fcfa0f0ee0d4d60549820ded16ce2168bc02909155481411a27d3027910250732382f3282e3204e458464d0303302a310283082c3180b4cc0a4244f46047428434089e440941cc00074271e5ce1d5c41d1c205c9c04c920489013536131201011406d131f4a7201d91f9da1c5ba1c1b80ccd00e8e40d8d8044880c8ce040860347a155481411a109261051e0812f18cb11b1831d9c6195861897e1857c090b805094098c0088b407cac08cb6078aa1594613d1811d0a10d02174841707c0b53109cc7191841f1d60bcca084b20e4e00b8c8094be068a41edd21e9d013916119340c4cc074a80e0dc0acc4064a00dcda0a4c20609e1fde11816916ce2168bc02d330290912d381292a12522250730001d20407178010b8917c448430444108881c204bc632c49760c69668656183e3e03b3b026300222d0313300c1d8061480f20852460574e0564c09c53c9b51c92824907ec8c8788b85034350393802e320252f8162684e458464d0957f0837b45a2f00b4cc0a4249a520941cc84).map fun r=>e9 r.tail (r.headD 0)
lemma euD:oX clauses [] 157 eBF=true:=XJ
def eBG:List nO:= [
  e9 [115,148,304,159,328,162,281,164,238,60,250,63,265,10,226,91,493,131,214,53,508,149,334,82,556,143,308,70,544,141,520,156,533,146,154,22,190,37] 139
]
lemma euE:oX clauses [] 165 eBG=true:=XJ
lemma eJw (v:Nat→Bool) (h:Sat v (clauses.base 149)):False:=by
  have ha : ∀ z∈([]:List Lit),holds v z:=by simp
  have h0:=a0T h
  have h1:dG v clauses 157:=kR ha eBE 149 h0 euC
  have h2:dG v clauses 165:=kR ha eBF 157 h1 euD
  have h3:dG v clauses 166:=kR ha eBG 165 h2 euE
  exact Dd ha h3 (e9 [328,162,283,165,326,83,434,150,506,155] 161) (XJ)
lemma reject {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (hc:iE μ kC)
    {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT (c7 μ 3) s rE true p)
    (hm:b9 s 0 1=5905) (hu:b9 (support p) 0 2=515)
    (hv:b9 (support p) 1 2=1042):False:=by
  have shape:Shape data (support p):=a63 entry hm hu hv cover
  obtain ⟨z,he,acc,hfoot⟩ :=Cj laws (wY hc)
    entry shape need picks e0w (plan data).foot
  apply eJw (kB data (support z) (plan data).roles)
  intro c hc'
  obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hc'
  let i:Fin 149:= ⟨j,List.mem_range.mp hj⟩
  refine wC.JM entry shape he acc ?_ (hints[i.val]?.getD .picked) (e8Y i)
  intro c h
  have hh:Br data picks=c:=Option.some.inj h
  exact hh ▸ hfoot
end BK.eIz
end
section
namespace jD
open iF
def ab7:List Potential:= [
  ⟨776,4178,22, #[0,0,0,0, -2,0,0,0,0,0,0, -1,2,0,0,0,0,1]⟩,⟨2776,16391,20, #[0,0,0,1,0,0,0, -1, -1,0,0,0,1,0,0,0,0,0]⟩,⟨2776,12295,20, #[0, -1, -1,1,0,0,0, -1, -1,1,0,0,1,0,0,1,0,0]⟩,⟨2780,16391,50, #[0,0,0,1,0,0,0, -1, -1,0,0,0,1,0,0,0,0,0]⟩,⟨2780,12295,20, #[1,0,0,0, -1, -1,1,0,0,0, -1, -1,1,0,0,1,0,0]⟩,
]
lemma dPC:ab7.all Potential.ok=true:=XJ
def co7:List Rejected:=dSa ++ dSb ++ dSc ++ dSd
lemma e8X:co7.all (rejects 1884)=true:=by
  simp only [co7,Z6,dvj,dvE,dvP,dvR,Bool.true_and]
def aTn:Array (Nat × Nat):=(xg.aaq ++
  co7.map (fun r=>(r.u,r.v)) ++ ab7.map (fun r=>(r.u,r.v))).toArray
lemma djS:g7=aTn:=by rfl
end jD
end
end
end
end
