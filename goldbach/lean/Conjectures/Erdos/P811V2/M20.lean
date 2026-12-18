import Conjectures.Erdos.P811V2.M19
open Bool renaming and_self → Z4
open Equiv renaming Perm → Z5, swap → Z6, symm_apply_apply → Z7, apply_symm_apply → Z8
open Finset renaming mem_map_equiv → Z9, mem_sdiff → ZA
open List renaming not_mem_nil → ZB, mem_cons → ZC, all_append → Zz0

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace jE
def c0R: List (Nat × Nat):= (aV.pairs 7 13 22 0xc8dd4ed3d2c0fd1d9acdc8ccced2cac0ec996ec78b4c655ac5428c4866c385ac23c2c1d81b3d80ab960a754ca32c5932c48b1148703083)
private lemma c0S :
    aZ 60 c0R= true:= p8ok
def c0T: List (Nat × Nat):= (aV.pairs 10 13 22 0x323b0660960aed6c132e581d57b0345b60542ac090d580cf1b0142f601f610e9eaa1cbd80367aa06af480cde78197cc032786063f240c5e30187c002d6cdc55)
private lemma c0U :
    aZ 60 c0T= true:= p8ok
def c0V: List (Nat × Nat):= (aV.pairs 10 13 22 0x3e21237c2245fb4489ed890fde1217be241f65469eb28c7d91167ac229f4044de98897cd112788223f1c445e50887c110cecfe16c8fc2982784bb5f08ecf60e)
private lemma c0W :
    aZ 60 c0V= true:= p8ok
def c0X: List (Nat × Nat):= (aV.pairs 10 13 7 0x1f50993e81317ce261f944a5f20947e55257c8a49)
private lemma c0Y :
    aZ 60 c0X= true:= p8ok
def dRT: Bucket:= ⟨60,surface [(0,0x14147e043636fe0008088800080888),(4,0x160006067e0012127e025656fe)],c0R ++ c0T ++ c0V ++ c0X⟩
lemma dTv: e8 dRT:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 60 (c0R ++ c0T ++ c0V ++ c0X)= true
    simp only [g5,Z4,
      c0S,c0U,c0W,c0Y]
def dRU: Bucket:= ⟨96,0,[]⟩
lemma dTw: e8 dRU :=
  ⟨p8ok,rfl,rfl⟩
def c15: List (Nat × Nat):= (aV.pairs 9 14 22 0x2010d23ff1a07f8ad0fe7561f9ea63f6d4a7e1a90fe54e1fb2963f352a7e0a50ff03c1fcc6c3f38d47ed1a4fc2341fc85c3f60b47e6164fc02c1e352d3c623c)
private lemma c16 :
    aZ 97 c15= true:= p8ok
def c17: List (Nat × Nat):= (aV.pairs 10 14 22 0x81cb0e817b0c816b0a810b0980ab088402f083b2d88352d282f2d083a2b88342b482e2b082829982229881c29681729481629281029180a2907dd6198051c27ff1c0)
private lemma c18 :
    aZ 97 c17= true:= p8ok
def c19: List (Nat × Nat):= (aV.pairs 10 14 22 0x86bb9486ab92864b9185eb9086b38c86a38a86438985e38885838685338485238284c381846380840b6883bb58835b4a82fb4883ab38834b2c82eb28828b19822b18)
private lemma c1a :
    aZ 97 c19= true:= p8ok
def c1b: List (Nat × Nat):= [(920,8640)]
private lemma c1c :
    aZ 97 c1b= true:= p8ok
def dRV: Bucket:= ⟨97,surface [(0,0x40000001000000000000000),(1,0x10000011500000115000000000000),(2,0x100010015000100150000000000),(3,0x50000001100000000),(4,0x2000000),(5,0x10000010500000111000003570000),(6,0x100010005000100110003005700),(7,0x1171757)],c15 ++ c17 ++ c19 ++ c1b⟩
lemma dTx: e8 dRV:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 97 (c15 ++ c17 ++ c19 ++ c1b)= true
    simp only [g5,Z4,
      c16,c18,c1a,c1c]
def c1d: List (Nat × Nat):= [(28,1793),(60,7753),(90,7781),(537,7941)]
private lemma c1e :
    aZ 98 c1d= true:= p8ok
def dRW: Bucket:= ⟨98,surface [(0,0x40000001000000010000000),(4,0x2000000)],c1d⟩
lemma dTy: e8 dRW:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 98 (c1d)= true
    exact c1e
def c1f: List (Nat × Nat):= (aV.pairs 10 14 22 0x7c56198b21c28ac1a48a69948a618c8a018689a18489494c88e94a88892c88292a87c90e87690c8940d488e0d28880b48820b287c09687609479f45a78643c1cd41c)
private lemma c1g :
    aZ 99 c1f= true:= p8ok
def c1h: List (Nat × Nat):= (aV.pairs 10 14 22 0x8fab9190638c90038a8fa3898f43868ee3848e83828e23818dcb4a8d6b2c8d0b198cab0e8c4b0c8beb0a8b8b098dc2d28d62b48d02998ca2968c42948be2928b8291)
private lemma c1i :
    aZ 99 c1h= true:= p8ok
def c1j: List (Nat × Nat):= [(914,9218),(916,9242)]
private lemma c1k :
    aZ 99 c1j= true:= p8ok
def dRX: Bucket:= ⟨99,surface [(0,0x40000001000000010000000),(1,0x1400000014000000500000),(2,0x14000000140000005000),(3,0x40000001000101050),(4,0x2000000),(5,0x400000010000002560000),(6,0x4000000100002005600),(7,0x161656)],c1f ++ c1h ++ c1j⟩
lemma dTz: e8 dRX:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 99 (c1f ++ c1h ++ c1j)= true
    simp only [g5,Z4,
      c1g,c1i,c1k]
def bgl: List (Nat × Nat):= [(26,1813),(28,1821),(60,7825),(90,7829),(537,7909)]
private lemma by0 :
    aZ 102 bgl= true:= p8ok
def dm0: Bucket:= ⟨102,surface [(0,0x40000001000000014000000),(4,0x2000000)],bgl⟩
lemma dGe: e8 dm0:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 102 (bgl)= true
    exact by0
def dm2: Bucket:= ⟨104,0,[]⟩
lemma dGf: e8 dm2 :=
  ⟨p8ok,rfl,rfl⟩
def bgm: List (Nat × Nat):= (aV.pairs 10 14 22 0x9182317cbe1970be1665fe14657e1277de1191207490c0727b145a6dfc556bec54775c52619c517aa43c76ec346d8c33650c32612c311d3c1c18fc16175c1514fc14)
private lemma by1 :
    aZ 106 bgm= true:= p8ok
def bgn: List (Nat × Nat):= [(564,9351),(593,9336),(594,9360)]
private lemma by2 :
    aZ 106 bgn= true:= p8ok
def dm3: Bucket:= ⟨106,surface [(0,0x14000004360000101e000010700000),(4,0x600000012000002560000)],bgm ++ bgn⟩
lemma dGg: e8 dm3:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 106 (bgm ++ bgn)= true
    simp only [g5,Z4,
      by1,by2]
def dmi: Bucket:= ⟨120,0,[]⟩
lemma dGh: e8 dmi :=
  ⟨p8ok,rfl,rfl⟩
def dmu: Bucket:= ⟨128,0,[]⟩
lemma dGi: e8 dmu :=
  ⟨p8ok,rfl,rfl⟩
def dmC: Bucket:= ⟨129,0,[]⟩
lemma dGj: e8 dmC :=
  ⟨p8ok,rfl,rfl⟩
def bhd: List (Nat × Nat):= (aV.pairs 13 14 15 0x12f070165c8e024b61885966308b2c060b2568c12caa180d94e300b29033125f862649e0c45942188926c23164c0426c950845)
private lemma by3 :
    aZ 130 bhd= true:= p8ok
def dmG: Bucket:= ⟨130,surface [(16,0x20200000000000000000),(17,0x200000000000000000),(24,0x10300000000000000000),(25,0x100000000000000000),(48,0x200000102000002020),(49,0x20),(56,0x30)],bhd⟩
lemma dGk: e8 dmG:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 130 (bhd)= true
    exact by3
def bhf: List (Nat × Nat):= (aV.pairs 12 14 22 0xa0221167f08259f620367c08059e416927785869d8161274854c9cc151a7185459c015126e852c9b414926b850e9a8143268850699c141665850499006926281869ea0516610105)
private lemma by4 :
    aZ 131 bhf= true:= p8ok
def bhg: List (Nat × Nat):= (aV.pairs 12 14 22 0xa8033129e8ca4a7432169b8c84b3a3132988c45a683112970c24a563032928c05a5030129109a4a3e261a8e0905a32231a8b08c5a2622b28808a4a1a2236850886a0e221682084d)
private lemma by5 :
    aZ 131 bhg= true:= p8ok
def bhh: List (Nat × Nat):= (aV.pairs 13 14 22 0x2c10c42d7f1845af830595e46096bb0c06d731805ae02a495b45432b38a8356a1505ac82a09584461aaf089655b110eab0220b5543612a906a654f0d44a981a495243432a30682d430d04)
private lemma by6 :
    aZ 131 bhh= true:= p8ok
def bhi: List (Nat × Nat):= (aV.pairs 13 14 8 0xb343a0b65c7412ca0e02d911c04b1c330d62c6416c40c525851886)
private lemma by7 :
    aZ 131 bhi= true:= p8ok
def dmI: Bucket:= ⟨131,surface [(2,0x200000000000000020),(3,0x1000000040),(10,0x10700000101000005070),(11,0x1000000050),(16,0x20200000002000002020),(17,0x600000101000002060),(18,0x20),(19,0x1000000040),(24,0x10300000001000001030),(25,0x100000001000000030),(26,0x10100000001000001030),(27,0x10),(34,0x100000004020),(35,0x40),(42,0x1000001070),(48,0x200000102000002020),(49,0x1000000060),(50,0x20),(51,0x40),(56,0x30),(58,0x30)],bhf ++ bhg ++ bhh ++ bhi⟩
lemma dGl: e8 dmI:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 131 (bhf ++ bhg ++ bhh ++ bhi)= true
    simp only [g5,Z4,
      by4,by5,by6,by7]
def bhu: List (Nat × Nat):= (aV.pairs 13 14 22 0x3004c02e039803bee19897d03216fd46265ee0c4abd0188b7ac3112f286215e20c05b47118b6822236ddc442dbe8883b65109b6b22116d7c421db58825b7110476a62036d34402cf96803)
private lemma by8 :
    aZ 134 bhu= true:= p8ok
def bhv: List (Nat × Nat):= (aV.pairs 14 14 22 0xb762083b702045b6a2043b64202bb5e2025b582023b52200b9f4e005b4c2003bad1c05bfb1c04ba718a4b9b1885ba11883b891845c0d1843c1f182cb8f1825c131824b951823c191822b83180d)
private lemma by9 :
    aZ 134 bhv= true:= p8ok
def bhw: List (Nat × Nat):= (aV.pairs 14 14 22 0xbbf2885bbe2883bb92843bb82825bb22805bb32803ba624c2ba02485b9a2483c1e244ab942445c182444b8e2443c122442c0c2425b882423b82240bc062405c002403b4620a3b40208bb7c2085)
private lemma bya :
    aZ 134 bhw= true:= p8ok
def bhx: List (Nat × Nat):= (aV.pairs 14 14 14 0xbe33883c243803bac3403bfa3402bef30a2be93083bdd302cbf4302abcb3024bd13023bd73022bc53003be22c85c252c05)
private lemma byb :
    aZ 134 bhx= true:= p8ok
def dmO: Bucket:= ⟨134,surface [(16,0x20280000002800002028),(17,0x200000000000002028),(24,0x14340000000000000020),(25,0x100000000000000020),(48,0x280000103c00002028),(49,0x1000000028),(56,0x30),(64,0x280000082800000828),(65,0x800000828),(72,0x43c0000002800000828),(73,0x40000000000000028),(80,0x80000002000000028),(81,0x28),(88,0x20),(89,0x20),(96,0x141c00000008),(97,0x400000008),(104,0xc),(112,0x8),(113,0x8)],bhu ++ bhv ++ bhw ++ bhx⟩
lemma dGm: e8 dmO:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 134 (bhu ++ bhv ++ bhw ++ bhx)= true
    simp only [g5,Z4,
      by8,by9,bya,byb]
def dmY: Bucket:= ⟨136,0,[]⟩
lemma dGn: e8 dmY :=
  ⟨p8ok,rfl,rfl⟩
def dn4: Bucket:= ⟨137,0,[]⟩
lemma dGo: e8 dn4 :=
  ⟨p8ok,rfl,rfl⟩
def dn5: Bucket:= ⟨138,0,[]⟩
lemma dGp: e8 dn5 :=
  ⟨p8ok,rfl,rfl⟩
def dn6: Bucket:= ⟨139,0,[]⟩
lemma dGq: e8 dn6 :=
  ⟨p8ok,rfl,rfl⟩
def dng: Bucket:= ⟨144,0,[]⟩
lemma dGr: e8 dng :=
  ⟨p8ok,rfl,rfl⟩
def dnj: Bucket:= ⟨145,0,[]⟩
lemma dGs: e8 dnj :=
  ⟨p8ok,rfl,rfl⟩
def ciC: List Bucket:= [dRT,dRU,dRV,dRW,dRX,dm0,dm2,dm3,dmi,dmu,dmC,dmG,dmI,dmO,dmY,dn4,dn5,dn6,dng,dnj]
def cTM: Nat := 0x30f4f0100054f000000001000000000000000
lemma dlR: cTM= w6 (ciC.map Bucket.u):= p8ok
lemma cCS {b: Bucket} (hb: b ∈ ciC): e8 b:= by
  simp only [ciC,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dTv
  · exact dTw
  · exact dTx
  · exact dTy
  · exact dTz
  · exact dGe
  · exact dGf
  · exact dGg
  · exact dGh
  · exact dGi
  · exact dGj
  · exact dGk
  · exact dGl
  · exact dGm
  · exact dGn
  · exact dGo
  · exact dGp
  · exact dGq
  · exact dGr
  · exact dGs
end jE
namespace jE
def cUu: Bucket:= ⟨1304,0,[]⟩
lemma dmH: e8 cUu :=
  ⟨p8ok,rfl,rfl⟩
def cUv: Bucket:= ⟨1312,0,[]⟩
lemma dmJ: e8 cUv :=
  ⟨p8ok,rfl,rfl⟩
def aRv: List (Nat × Nat):= (aV.pairs 12 15 16 0xc7f7207e18e20dabdc11a6db803eeb2a078fc520dbf4a11a8894036fc6246a20c40dab8851a6d10832c1204e37e408c1778038181003)
private lemma bhe :
    aZ 1316 aRv= true:= p8ok
def cUw: Bucket:= ⟨1316,surface [(0,0x8800000088),(1,0x800000008),(2,0x800000008),(8,0x800000008),(9,0x8),(10,0x8),(16,0x800000008),(17,0x8),(18,0x8)],aRv⟩
lemma dmK: e8 cUw:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1316 (aRv)= true
    exact bhe
def cUx: Bucket:= ⟨1320,0,[]⟩
lemma dmL: e8 cUx :=
  ⟨p8ok,rfl,rfl⟩
def aRw: List (Nat × Nat):= (aV.pairs 11 15 9 0x3204c83700308d450c036b1228d3748832c4209c708823061a01c0cc803)
private lemma bhj :
    aZ 1324 aRw= true:= p8ok
def cUy: Bucket:= ⟨1324,surface [(0,0x8800000088),(1,0x800000008),(8,0x800000008),(9,0x8)],aRw⟩
lemma dmM: e8 cUy:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1324 (aRw)= true
    exact bhj
def cUz: Bucket:= ⟨1336,0,[]⟩
lemma dmN: e8 cUz :=
  ⟨p8ok,rfl,rfl⟩
def aRx: List (Nat × Nat):= (aV.pairs 14 16 10 0x8640c20d756f0238610828d396e0238628448dafb5083521d408ce04c12335a1028c38a4023)
private lemma bhk :
    aZ 1344 aRx= true:= p8ok
def cUA: Bucket:= ⟨1344,surface [(0,0x800000000),(1,0x800000000),(2,0x800000000),(32,0x800000000),(33,0x8),(34,0x800000000),(64,0x800000000),(65,0x800000000),(96,0x800000000),(97,0x8)],aRx⟩
lemma dmP: e8 cUA:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1344 (aRx)= true
    exact bhk
def aRy: List (Nat × Nat):= (aV.pairs 13 16 22 0x21c023050e9118086b88934350448e1a22244fda7106808d881bdddc409969610ad7ab08361b5840a932c08cc1d60068d621a446090d01e558498e0ac24665d612235b905198e4828458e404e1c82023)
private lemma bhl :
    aZ 1345 aRy= true:= p8ok
def aRz: List (Nat × Nat):= (aV.pairs 14 16 16 0x86e8c60a1b4318087c0c48a1ea31038790c40a1de30838760c205762f02342a3c00dcf9e1267207848a19620a3867082853a2e0238730461a1c61184)
private lemma bhm :
    aZ 1345 aRz= true:= p8ok
def cUB: Bucket:= ⟨1345,surface [(0,0x8800000000),(1,0xa00000000),(2,0x4c00000000),(3,0x1100000000),(32,0x800000008),(33,0x2a),(34,0x4c0000004c),(35,0x55),(64,0x800000000),(65,0xa00000000),(66,0x4400000000),(96,0x800000008),(97,0xa),(98,0x40000000c),(99,0x5)],aRy ++ aRz⟩
lemma dmQ: e8 cUB:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1345 (aRy ++ aRz)= true
    simp only [g5,Z4,
      bhl,bhm]
def aRA: List (Nat × Nat):= (aV.pairs 14 16 16 0x8820c40e20230835f23c08d156f00387d8828d474e02387f0448e02f51036c35420d4935023305d400ce10c12335d1028c59440270e59008c0f34007)
private lemma bhn :
    aZ 1346 aRA= true:= p8ok
def cUC: Bucket:= ⟨1346,surface [(0,0x8800000080),(1,0x800000000),(2,0x800000000),(32,0x800000008),(33,0x8),(34,0x800000008),(64,0x800000000),(65,0x800000000),(96,0x800000008),(97,0x8),(98,0x8)],aRA⟩
lemma dmR: e8 cUC:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1346 (aRA)= true
    exact bhn
def aRB: List (Nat × Nat):= (aV.pairs 14 16 22 0x8868829a21420a38838828a0c260867e37820dec1e0824cc7809939ce0234967808a2381123868d448596f50856c05420d87350814c49409548d502348d14084e16c12335e9028c9c040831669009c39c4023)
private lemma bho :
    aZ 1348 aRB= true:= p8ok
def aRC: List (Nat × Nat):= (aV.pairs 14 16 19 0x2244318288f8c60226831228988c48223230a288b0c28225c30838958c20a25030818928c201636f0245d73c08d71b70225a43c085606f0208898861a220218272df8499c45e122)
private lemma bhp :
    aZ 1348 aRC= true:= p8ok
def cUD: Bucket:= ⟨1348,surface [(0,0x8800000000),(1,0x800000008),(2,0x800000000),(32,0x2a00000000),(33,0x2a),(34,0xa00000000),(64,0x4c00000000),(65,0x4c0000004c),(66,0x4400000000),(67,0x44),(96,0x1f00000000),(97,0x50000000f),(98,0x500000000),(99,0x5)],aRB ++ aRC⟩
lemma dmS: e8 cUD:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1348 (aRB ++ aRC)= true
    simp only [g5,Z4,
      bho,bhp]
def aRD: List (Nat × Nat):= (aV.pairs 13 15 22 0xd83b083c3cb08198c30259e3b02391d30215ccb0038d921a4840e1868162182798612670e612366061225a3e106516610349b61026c020a363c20a14e320832d020271d1202304ee0070362003)
private lemma bhq :
    aZ 1349 aRD= true:= p8ok
def aRE: List (Nat × Nat):= (aV.pairs 14 16 22 0x7e4f820dec7e0824cf780993a8e02349978088b03e0062e33800c96be0028ad8461a2b011848aa8460a2bc11808a60449a1fd51248a48448e239512286a5448618b51207eeb441a02951037bd344099755085)
private lemma bhr :
    aZ 1349 aRE= true:= p8ok
def aRF: List (Nat × Nat):= (aV.pairs 14 16 22 0x8b20c2062c2308058f3c091768f0235a8dc089696f02142bbc00d01970028a00861a27a218272f78499c4be1226a338419a65e10368a7840a27420a687df829226e20a38857828a197e0a1861782820c86086)
private lemma bhs :
    aZ 1349 aRF= true:= p8ok
def aRG: List (Nat × Nat):= (aV.pairs 14 16 10 0x8a90c60a29e31808bb0c48a2e631208b80c40e2da31028a30c28a28630a08b50c20e2ce3082)
private lemma bht :
    aZ 1349 aRG= true:= p8ok
def cUE: Bucket:= ⟨1349,surface [(0,0x8800000088),(1,0xa00000008),(2,0x4c0000004c),(3,0x1000000044),(32,0x2a00000008),(33,0x2a),(34,0x5f0000004c),(35,0x55),(64,0x4c0000004c),(65,0x5f0000004c),(66,0x440000004c),(67,0x44),(96,0x1e0000000c),(97,0x50000000f),(98,0x50000000c),(99,0x5)],aRD ++ aRE ++ aRF ++ aRG⟩
lemma dmT: e8 cUE:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1349 (aRD ++ aRE ++ aRF ++ aRG)= true
    simp only [g5,Z4,
      bhq,bhr,bhs,bht]
def aRH: List (Nat × Nat):= (aV.pairs 13 16 22 0x229962470d7b1217985882c06ac40dd416202cbdb0856c4d841b0fec20531e604a9e0b023490181095ecc014b9360064af3001388b0919465840cd8641464e6208316990138750808c0a3c00e0392003)
private lemma bhy :
    aZ 1350 aRH= true:= p8ok
def aRI: List (Nat × Nat):= (aV.pairs 14 16 22 0x8c40c20564370245dbdc08d69d70225c53c0850b5700341cbc0062fe21868be08609cc9e126715f8489a6be1038bc8829a275e0a3886f828a0ce60867e67820decde0824cdf809947ae023497f8088c10e003)
private lemma bhz :
    aZ 1350 aRI= true:= p8ok
def aRJ: List (Nat × Nat):= (aV.pairs 14 16 7 0x230a31828cb8c48a32831038c88c40630430a28c70c20e3163082)
private lemma bhA :
    aZ 1350 aRJ= true:= p8ok
def cUF: Bucket:= ⟨1350,surface [(0,0x8800000088),(1,0x800000008),(2,0x800000008),(32,0x2a0000002a),(33,0x2a),(34,0xa0000002a),(64,0x4c00000008),(65,0x4c0000004c),(66,0x4400000008),(67,0x44),(96,0x1e0000000a),(97,0x40000000e),(98,0x40000000a),(99,0x4)],aRH ++ aRI ++ aRJ⟩
lemma dmU: e8 cUF:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1350 (aRH ++ aRI ++ aRJ)= true
    simp only [g5,Z4,
      bhy,bhz,bhA]
def aRK: List (Nat × Nat):= (aV.pairs 15 16 10 0x23402811c67450218cd08046d8ca420d8854840a93e9023491920426c62028cc7e4050875c8023)
private lemma bhB :
    aZ 1352 aRK= true:= p8ok
def cUG: Bucket:= ⟨1352,surface [(0,0x800000000),(1,0xa00000000),(32,0xa00000000),(33,0xa),(128,0x800000000),(160,0xa00000000)],aRK⟩
lemma dmV: e8 cUG:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1352 (aRK)= true
    exact bhB
def aRL: List (Nat × Nat):= (aV.pairs 13 15 15 0xcc3b085d92b083c48b0819953025a52b023929302157e3005611b0034b230016c920a364220a155ea0852d620271da202305ae007)
private lemma bhC :
    aZ 1354 aRL= true:= p8ok
def cUH: Bucket:= ⟨1354,surface [(0,0x8800000080),(1,0xa00000020),(32,0x2a0000002a),(33,0x2a)],aRL⟩
lemma dmW: e8 cUH:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1354 (aRL)= true
    exact bhC
def aRM: List (Nat × Nat):= (aV.pairs 13 15 11 0xcc0b085d8fb083c45b08199230259e6b02392630216cc20a364520a14e920832d920271dd2023)
private lemma bhD :
    aZ 1356 aRM= true:= p8ok
def cUI: Bucket:= ⟨1356,surface [(0,0x8800000000),(1,0xa00000008),(32,0x2a00000000),(33,0x2a)],aRM⟩
lemma dmX: e8 cUI:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1356 (aRM)= true
    exact bhD
def aRN: List (Nat × Nat):= (aV.pairs 15 16 10 0x23523011c69860228d6082451a31008dc5dd0912769a02349af40447146048ccc6c09107808023)
private lemma bhE :
    aZ 1360 aRN= true:= p8ok
def cUJ: Bucket:= ⟨1360,surface [(0,0x800000000),(2,0xc00000000),(64,0xc00000000),(66,0x400000000),(128,0x800000000),(130,0x400000000),(192,0xc00000000)],aRN⟩
lemma dmZ: e8 cUJ:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1360 (aRN)= true
    exact bhE
def aRO: List (Nat × Nat):= (aV.pairs 14 15 10 0x3987c24dc51e1229a7f0134eeb808e4fbc044f36c1267176091b3330488b70804e3c64023)
private lemma bhF :
    aZ 1361 aRO= true:= p8ok
def cUK: Bucket:= ⟨1361,surface [(0,0x8800000000),(2,0x4c00000000),(64,0x4c00000000),(66,0x4400000000)],aRO⟩
lemma dn0: e8 cUK:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1361 (aRO)= true
    exact bhF
def aRP: List (Nat × Nat):= (aV.pairs 14 15 11 0x733f849b8c7c245349e026a407011c9df8089e79824ce34c123669609116f9009c79880460afc007)
private lemma bhG :
    aZ 1362 aRP= true:= p8ok
def cUL: Bucket:= ⟨1362,surface [(0,0x8800000080),(2,0x4c00000000),(64,0x4c00000000),(66,0x4400000000)],aRP⟩
lemma dn1: e8 cUL:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1362 (aRP)= true
    exact bhG
def aRQ: List (Nat × Nat):= (aV.pairs 14 15 10 0x39ffc24dc87e1229a1f0134ebb808e4e3c044f42c12671d6091b3630488b88804e3d24023)
private lemma bhH :
    aZ 1364 aRQ= true:= p8ok
def cUM: Bucket:= ⟨1364,surface [(0,0x8800000000),(2,0x4c00000000),(64,0x4c00000000),(66,0x4400000000)],aRQ⟩
lemma dn2: e8 cUM:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1364 (aRQ)= true
    exact bhH
def aRR: List (Nat × Nat):= [(35,3937),(16419,36216)]
private lemma bhI :
    aZ 1368 aRR= true:= p8ok
def cUN: Bucket:= ⟨1368,surface [(0,0x800000000),(128,0x800000000)],aRR⟩
lemma dn3: e8 cUN:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 1368 (aRR)= true
    exact bhI
def ciN: List Bucket:= [cUu,cUv,cUw,cUx,cUy,cUz,cUA,cUB,cUC,cUD,cUE,cUF,cUG,cUH,cUI,cUJ,cUK,cUL,cUM,cUN]
def cTS: Nat:= (0x11715770100111101 <<< 1304)
lemma dlX: cTS= w6 (ciN.map Bucket.u):= p8ok
lemma cCY {b: Bucket} (hb: b ∈ ciN): e8 b:= by
  simp only [ciN,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dmH
  · exact dmJ
  · exact dmK
  · exact dmL
  · exact dmM
  · exact dmN
  · exact dmP
  · exact dmQ
  · exact dmR
  · exact dmS
  · exact dmT
  · exact dmU
  · exact dmV
  · exact dmW
  · exact dmX
  · exact dmZ
  · exact dn0
  · exact dn1
  · exact dn2
  · exact dn3
end jE
namespace jE
def chV: Bucket:= ⟨16993,0,[]⟩
lemma d0Z: e8 chV :=
  ⟨p8ok,rfl,rfl⟩
def chW: Bucket:= ⟨17000,0,[]⟩
lemma d10: e8 chW :=
  ⟨p8ok,rfl,rfl⟩
def aGq: List (Nat × Nat):= (aV.pairs 15 16 9 0x57625028aec08890e11a502158848341f34904853812050ac3211a14de42241f308428)
private lemma b7V :
    aZ 17024 aGq= true:= p8ok
def chX: Bucket:= ⟨17024,surface [(8,0x100000001000000010000000000),(32,0x100000001000000010000000000),(40,0x100),(136,0x1000000000000000000),(160,0x10000000000)],aGq⟩
lemma d11: e8 chX:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17024 (aGq)= true
    exact b7V
def chY: Bucket:= ⟨17025,0,[]⟩
lemma d12: e8 chY :=
  ⟨p8ok,rfl,rfl⟩
def aGr: List (Nat × Nat):= (aV.pairs 13 16 8 0xa0edc3446a3e12233d7050e0eb4085f916242b1891a14e448907cf2428)
private lemma b7W :
    aZ 17026 aGr= true:= p8ok
def chZ: Bucket:= ⟨17026,surface [(8,0x100000001000000010000000000),(24,0x1000000000000000000),(40,0x100),(48,0x100000001000000010000000000)],aGr⟩
lemma d13: e8 chZ:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17026 (aGr)= true
    exact b7W
def ci0: Bucket:= ⟨17027,0,[]⟩
lemma d14: e8 ci0 :=
  ⟨p8ok,rfl,rfl⟩
def aGs: List (Nat × Nat):= (aV.pairs 14 16 9 0x287ff828a1f7b12284364688d159122355e428a10561a2357d8488d0d60a1c2f5408)
private lemma b7X :
    aZ 17030 aGs= true:= p8ok
def ci1: Bucket:= ⟨17030,surface [(40,0x100),(48,0x100000001000000010000000000),(72,0x100000001000000010000000000),(88,0x1000000000000000000),(112,0x10000000000)],aGs⟩
lemma d15: e8 ci1:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17030 (aGs)= true
    exact b7X
def aGt: List (Nat × Nat):= (aV.pairs 15 16 16 0xaf08a8015de94182bae6820576e5028aed1a0415de11182bb622245764c440aeb18840e1aa502159448341f4c904853b12050ac9211a14ea42241f488428)
private lemma b7Y :
    aZ 17032 aGt= true:= p8ok
def ci2: Bucket:= ⟨17032,surface [(8,0x100000001000000010000000000),(32,0x100000001000000010000000000),(40,0x100),(136,0x1000001010000000100000000),(160,0x1000000010000010100000000),(168,0x1)],aGt⟩
lemma d16: e8 ci2:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17032 (aGt)= true
    exact b7Y
def ci3: Bucket:= ⟨17033,0,[]⟩
lemma d17: e8 ci3 :=
  ⟨p8ok,rfl,rfl⟩
def ci4: Bucket:= ⟨17040,0,[]⟩
lemma d18: e8 ci4 :=
  ⟨p8ok,rfl,rfl⟩
def ci5: Bucket:= ⟨17041,0,[]⟩
lemma d19: e8 ci5 :=
  ⟨p8ok,rfl,rfl⟩
def ci6: Bucket:= ⟨17042,0,[]⟩
lemma d1a: e8 ci6 :=
  ⟨p8ok,rfl,rfl⟩
def ci7: Bucket:= ⟨17048,0,[]⟩
lemma d1b: e8 ci7 :=
  ⟨p8ok,rfl,rfl⟩
def aGu: List (Nat × Nat):= [(1064,16041),(1096,21441),(1128,22113),(17480,44793)]
private lemma b7Z :
    aZ 17056 aGu= true:= p8ok
def ci8: Bucket:= ⟨17056,surface [(8,0x100000001000000010000000000),(136,0x1000000000000000000)],aGu⟩
lemma d1c: e8 ci8:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17056 (aGu)= true
    exact b7Z
def ci9: Bucket:= ⟨17060,0,[]⟩
lemma d1d: e8 ci9 :=
  ⟨p8ok,rfl,rfl⟩
def cia: Bucket:= ⟨17072,0,[]⟩
lemma d1e: e8 cia :=
  ⟨p8ok,rfl,rfl⟩
def cib: Bucket:= ⟨17076,0,[]⟩
lemma d1f: e8 cib :=
  ⟨p8ok,rfl,rfl⟩
def cic: Bucket:= ⟨17280,0,[]⟩
lemma d1g: e8 cic :=
  ⟨p8ok,rfl,rfl⟩
def cid: Bucket:= ⟨17281,0,[]⟩
lemma d1h: e8 cid :=
  ⟨p8ok,rfl,rfl⟩
def cie: Bucket:= ⟨17282,0,[]⟩
lemma d1i: e8 cie :=
  ⟨p8ok,rfl,rfl⟩
def bwN: List Bucket:= [chV,chW,chX,chY,chZ,ci0,ci1,ci2,ci3,ci4,ci5,ci6,ci7,ci8,ci9,cia,cib,cic,cid,cie]
def cgT: Nat:= (0x7 <<< 17280) ||| (0x1100110107034f00000102 <<< 16992)
lemma d06: cgT= w6 (bwN.map Bucket.u):= p8ok
lemma ciG {b: Bucket} (hb: b ∈ bwN): e8 b:= by
  simp only [bwN,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d0Z
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d14
  · exact d15
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d1a
  · exact d1b
  · exact d1c
  · exact d1d
  · exact d1e
  · exact d1f
  · exact d1g
  · exact d1h
  · exact d1i
end jE
namespace jE
def dqC: List (Nat × Nat):= P8.net 14 4 50 0x7c425f1087c40df1027c405f1006c309b0c06c2c9b0b06c289b0a06c249b0916c241b0836c209b0816c201b0426c101b0387c0d2f0327c0c5f0306c0b2b02a6c0a5b0286c091b023ac089b0216c081b0187c052f0127c045f0106c032b00a6c025b0086c011b003ac009b0016c0026e01
lemma bZm: dqC.all l8= true:= p8ok
def dqD: List (Nat × Nat):= P8.net 15 4 50 0x200043c01878016e806dd003b8a0771074e209dc40bb880b70536e0a2dc10db820b70156e026dc045b803b70056e006dc0053601a6c00cd4819a81db50266a02cd4029a18d3430a68434d0829a0953411a68214d00e9a0153401a68014c80699001318226300ec509d8a03b12a76250ec489d8903b10a
lemma bZn: dqD.all l8= true:= p8ok
def dqE: List (Nat × Nat):= P8.net 15 4 50 0xe0283404c2809450124a024140476808c50115a022140432808450104a0200403c08070300d160190c03118060100b1201504029080501009d201304025080481008d20110402108040d0071200d0401908030f005160090c01118020d0031200504009080101001e200314005680081000d200104001
lemma bZo: dqE.all l8= true:= p8ok
def dqF: List (Nat × Nat):= P8.net 15 3 50 0x30408c1013040140d45034940d05031940c45030940c0102d040b2102c040a61029040a2102804098502504092102444090102244088102194085502104083102084081102004078701d0c072301c1406c101a8406810199406550190406310188406110181405a50163c05470149c051
lemma bZp: dqF.all l8= true:= p8ok
def dqG: List (Nat × Nat):= P8.net 15 4 50 0x26108cc210a84191082a2104c42088840f1081aa102d4204884071080a2100c4200283845070020d2041a0183201062020c314184083041060420c01c14c3829470520e0a31c144382847050060960c12a182503049860920c122182403046060888c110382183042860848c1081820c70414e0820c103
lemma bZq: dqG.all l8= true:= p8ok
def dqH: List (Nat × Nat):= P8.net 15 4 50 0x2149042910852010a242144042862850a50a102141842820850210a00613804268684c890988213084260684b170949e128bc250a8494d0925a124542466848ad0911a121d424268482d0901211c4c23458462b08c221162422948451108992112c422448446908892110a42208843310862e10a4c212
lemma bZr: dqH.all l8= true:= p8ok
def dqI: List (Nat × Nat):= P8.net 15 4 50 0x122092441148820910292204444064880b110112201a4402488029100061c8043882870810e0821c0843803869470d20e1a11c3401865830ca061920c3201863030c4461881c30c1861430c2461840c3063860a70c1061818c3021860230c00a169142d02858450b00215a042b00854810a80214c14294
lemma bZs: dqI.all l8= true:= p8ok
def dqJ: List (Nat × Nat):= P8.net 15 4 50 0x22302c460488c031180022c20458008a8c1151022a10454008a481148162830450508a081140d62810450108a001129022500448408900911d1223824464488c091162222a24452488a2911412225244488888c91116222224443488849110522202443448862910c12212a44244884291081220c44414
lemma bZt: dqJ.all l8= true:= p8ok
def cj0: List (Nat × Nat):= dqC ++ dqD ++ dqE ++ dqF ++ dqG ++ dqH ++ dqI ++ dqJ
def cVE: Nat:= (0x33000000000000000000000000000000110000000000000055000000110000007f00000000000000000000001100000011001100110117057f001300330117057f000000000000000000000000000101170000000000000505000011110103177f0000000000050005001100110117037f000101170107077f0113137f031717ff000000000000000500000011000101570000000000001555000015550103177f0000000000150055001500550117037f0115157f051717ff111717ff171717ff <<< 16384) ||| (0x3 <<< 15360) ||| (0x3 <<< 14848) ||| (0x10000000f0000000000000000000003030000070f <<< 14336) ||| (0x3 <<< 13824) ||| (0x10000000f <<< 13568) ||| (0x300030007000f <<< 13312) ||| (0x3000000000000000000000000000000050000000000000005000005050000070f0000000000000005000500050007000f00000000000000050117171f0117171f <<< 12288) ||| (0x2 <<< 11776)
lemma dq4: cVE= w6 (cj0.map Prod.fst):= p8ok
lemma cDa: cj0.all l8= true:= by
  simp only [cj0,Zz0,bZm,bZn,bZo,bZp,bZq,bZr,bZs,bZt,Z4]
end jE
namespace jE
def dq6: List (Nat × Nat):= P8.net 7 4 50 0xa19422825001e0381682cd590b11600b015a2a0520a013a2604a09011a220420818e21a0320624b19572824d4909112103886b0c0168280480800f01882b0400680800800
lemma bYQ: dq6.all l8= true:= p8ok
def dq7: List (Nat × Nat):= P8.net 8 3 50 0x4c89812ca5049091120a354608b1142244408650aa10418821022003c3742e45c13606a0d019932a640c6188308604b4961aaf546a4d45a824dc9892924a4848f91922e44
lemma bYR: dq7.all l8= true:= p8ok
def dq8: List (Nat × Nat):= P8.net 9 2 50 0x18cb18e2bc5189b12622c418770c614c2584306e0bc1181b02602c00780e09b1352694d099932a64cc898d316624c29833005c0b41642c0560aa1522a0530a4146288508a0
lemma bYS: dq8.all l8= true:= p8ok
def dq9: List (Nat × Nat):= P8.net 10 4 50 0x880620027089c006901a00660d941648591164098c062818906201862610182060418015a05603560d543548d513540d4c3528d483518d453510d423504d4014e053414c853114c052c14a85281498524148c5221484520
lemma bYT: dq9.all l8= true:= p8ok
def dqa: List (Nat × Nat):= P8.net 10 4 50 0x699126209842606962e527945e50a929a496922a466915a44690ea426905a4048e263458c563088b122948a22264896224488d22248852208866218985ae14984a611984220ea83220a8826208881e206a816a04880e202
lemma bYU: dqa.all l8= true:= p8ok
def dqb: List (Nat × Nat):= P8.net 10 2 50 0x71070ef0c70a709708706f05f047037027017002f02e0ad8ad2ad0acaac8ac2ac02b82b42b02ac2a82a42a0299298296a94292291290a8c28a289288286a85a84283282281280278670268
lemma bYV: dqb.all l8= true:= p8ok
def dqc: List (Nat × Nat):= P8.net 11 4 50 0x1208a410881d1031205a40a4812902220324058808900d201240148000e60dca0b9217222e409c6038a07120e201c3138407040e041c00b6816c06d60da91b5036946d20da11b4016702cd05980b2c16502c905900b1916306c505890b11
lemma bYW: dqc.all l8= true:= p8ok
def dqd: List (Nat × Nat):= P8.net 11 4 50 0x242848409069208240848048f091d1238246c48d09191230245a48b0915622a245248a29142226244a4892912222324458888910d2212441488090e121a2431486090b1215242948509095212242348449085210241a4830905620a2412
lemma bYX: dqd.all l8= true:= p8ok
def ciW: List (Nat × Nat):= dq6 ++ dq7 ++ dq8 ++ dq9 ++ dqa ++ dqb ++ dqc ++ dqd
def cVA: Nat:= 0x3f011111110537177f0113173f05375f7f000000000000000000000000011717570000010101050505011111110317577f0001000101050505011111110357177f010101170107077f0113137f035757ff0000000000000005000000110117175700000101011715770117155f033f577f00010001011517770115175f03573f7f0115157f053737ff111f1fff177f7fff
lemma dq0: cVA= w6 (ciW.map Prod.fst):= p8ok
lemma cD6: ciW.all l8= true:= by
  simp only [ciW,Zz0,bYQ,bYR,bYS,bYT,bYU,bYV,bYW,bYX,Z4]
end jE
namespace jE
def chb: Bucket:= ⟨16423,0,[]⟩
lemma d0l: e8 chb :=
  ⟨p8ok,rfl,rfl⟩
def chc: Bucket:= ⟨16424,0,[]⟩
lemma d0m: e8 chc :=
  ⟨p8ok,rfl,rfl⟩
def aGl: List (Nat × Nat):= (aV.pairs 10 15 14 0x2bcade15c76d8ad4b68559db22b98d715ae6b0ab63545555a62a1ad214cb6887fea783f95361f6a9a0f854c8)
private lemma b7Q :
    aZ 16425 aGl= true:= p8ok
def chd: Bucket:= ⟨16425,surface [(1,0x10000010101000000000000000000),(5,0x10000010101000101010001010100)],aGl⟩
lemma d0n: e8 chd:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 16425 (aGl)= true
    exact b7Q
def che: Bucket:= ⟨16428,0,[]⟩
lemma d0o: e8 che :=
  ⟨p8ok,rfl,rfl⟩
def chf: Bucket:= ⟨16440,0,[]⟩
lemma d0p: e8 chf :=
  ⟨p8ok,rfl,rfl⟩
def chg: Bucket:= ⟨16444,0,[]⟩
lemma d0q: e8 chg :=
  ⟨p8ok,rfl,rfl⟩
def chj: Bucket:= ⟨16480,0,[]⟩
lemma d0r: e8 chj :=
  ⟨p8ok,rfl,rfl⟩
def aGm: List (Nat × Nat):= (aV.pairs 10 15 22 0x2b76da15796c8aec35c56e9ac2af0d5155a698a893485341a22005ad0ff1d587c8ea83f07521fe1a70f90d307e069440093c1fe29b0fc14d07c8a643fc12e1f80960f904a8)
private lemma b7R :
    aZ 16481 aGm= true:= p8ok
def aGn: List (Nat × Nat):= (aV.pairs 10 15 15 0x6121e62fb9f217dc788afb7b45767d62af3ea15bbf48aec79c55e3cc2b75e5155af18a68788544bc22becde15d96d8)
private lemma b7S :
    aZ 16481 aGn= true:= p8ok
def chk: Bucket:= ⟨16481,surface [(1,0x10000010101000101010000000000),(2,0x100010101000101010000000000),(5,0x10000010101000101010001010100),(6,0x100010101000101010001010100),(7,0x1010100)],aGm ++ aGn⟩
lemma d0s: e8 chk:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 16481 (aGm ++ aGn)= true
    simp only [g5,Z4,
      b7R,b7S]
def chl: Bucket:= ⟨16482,0,[]⟩
lemma d0t: e8 chl :=
  ⟨p8ok,rfl,rfl⟩
def chm: Bucket:= ⟨16483,0,[]⟩
lemma d0u: e8 chm :=
  ⟨p8ok,rfl,rfl⟩
def cho: Bucket:= ⟨16486,0,[]⟩
lemma d0v: e8 cho :=
  ⟨p8ok,rfl,rfl⟩
def chs: Bucket:= ⟨16488,0,[]⟩
lemma d0w: e8 chs :=
  ⟨p8ok,rfl,rfl⟩
def cht: Bucket:= ⟨16490,0,[]⟩
lemma d0x: e8 cht :=
  ⟨p8ok,rfl,rfl⟩
def chu: Bucket:= ⟨16504,0,[]⟩
lemma d0y: e8 chu :=
  ⟨p8ok,rfl,rfl⟩
def chv: Bucket:= ⟨16512,0,[]⟩
lemma d0z: e8 chv :=
  ⟨p8ok,rfl,rfl⟩
def chw: Bucket:= ⟨16513,0,[]⟩
lemma d0A: e8 chw :=
  ⟨p8ok,rfl,rfl⟩
def chx: Bucket:= ⟨16514,0,[]⟩
lemma d0B: e8 chx :=
  ⟨p8ok,rfl,rfl⟩
def chy: Bucket:= ⟨16515,0,[]⟩
lemma d0C: e8 chy :=
  ⟨p8ok,rfl,rfl⟩
def chz: Bucket:= ⟨16518,0,[]⟩
lemma d0D: e8 chz :=
  ⟨p8ok,rfl,rfl⟩
def chA: Bucket:= ⟨16520,0,[]⟩
lemma d0E: e8 chA :=
  ⟨p8ok,rfl,rfl⟩
def bwL: List Bucket:= [chb,chc,chd,che,chf,chg,chj,chk,chl,chm,cho,chs,cht,chu,chv,chw,chx,chy,chz,chA]
def cgR: Nat:= (0x14f0100054f000000001100138 <<< 16420)
lemma d04: cgR= w6 (bwL.map Bucket.u):= p8ok
lemma ciE {b: Bucket} (hb: b ∈ bwL): e8 b:= by
  simp only [bwL,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d0l
  · exact d0m
  · exact d0n
  · exact d0o
  · exact d0p
  · exact d0q
  · exact d0r
  · exact d0s
  · exact d0t
  · exact d0u
  · exact d0v
  · exact d0w
  · exact d0x
  · exact d0y
  · exact d0z
  · exact d0A
  · exact d0B
  · exact d0C
  · exact d0D
  · exact d0E
end jE
namespace jE
def chB: Bucket:= ⟨16521,0,[]⟩
lemma d0F: e8 chB :=
  ⟨p8ok,rfl,rfl⟩
def chC: Bucket:= ⟨16528,0,[]⟩
lemma d0G: e8 chC :=
  ⟨p8ok,rfl,rfl⟩
def chD: Bucket:= ⟨16529,0,[]⟩
lemma d0H: e8 chD :=
  ⟨p8ok,rfl,rfl⟩
def chE: Bucket:= ⟨16530,0,[]⟩
lemma d0I: e8 chE :=
  ⟨p8ok,rfl,rfl⟩
def chF: Bucket:= ⟨16536,0,[]⟩
lemma d0J: e8 chF :=
  ⟨p8ok,rfl,rfl⟩
def aGo: List (Nat × Nat):= [(200,16061),(1096,21345),(1128,22017),(17480,44712)]
private lemma b7T :
    aZ 16544 aGo= true:= p8ok
def chG: Bucket:= ⟨16544,surface [(1,0x1000000000000000000),(8,0x100000001000000000000000000),(136,0x1000000000000000000)],aGo⟩
lemma d0K: e8 chG:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 16544 (aGo)= true
    exact b7T
def aGp: List (Nat × Nat):= [(1096,21469),(1128,22137),(2248,36195),(3144,24493)]
private lemma b7U :
    aZ 16546 aGp= true:= p8ok
def chH: Bucket:= ⟨16546,surface [(8,0x100000001000000000000000000),(17,0x1000000000000000000),(24,0x1000000000000000000)],aGp⟩
lemma d0L: e8 chH:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 16546 (aGp)= true
    exact b7U
def chI: Bucket:= ⟨16548,0,[]⟩
lemma d0M: e8 chI :=
  ⟨p8ok,rfl,rfl⟩
def chJ: Bucket:= ⟨16550,0,[]⟩
lemma d0N: e8 chJ :=
  ⟨p8ok,rfl,rfl⟩
def chK: Bucket:= ⟨16560,0,[]⟩
lemma d0O: e8 chK :=
  ⟨p8ok,rfl,rfl⟩
def chL: Bucket:= ⟨16562,0,[]⟩
lemma d0P: e8 chL :=
  ⟨p8ok,rfl,rfl⟩
def chM: Bucket:= ⟨16564,0,[]⟩
lemma d0Q: e8 chM :=
  ⟨p8ok,rfl,rfl⟩
def chN: Bucket:= ⟨16768,0,[]⟩
lemma d0R: e8 chN :=
  ⟨p8ok,rfl,rfl⟩
def chO: Bucket:= ⟨16769,0,[]⟩
lemma d0S: e8 chO :=
  ⟨p8ok,rfl,rfl⟩
def chP: Bucket:= ⟨16770,0,[]⟩
lemma d0T: e8 chP :=
  ⟨p8ok,rfl,rfl⟩
def chQ: Bucket:= ⟨16774,0,[]⟩
lemma d0U: e8 chQ :=
  ⟨p8ok,rfl,rfl⟩
def chR: Bucket:= ⟨16776,0,[]⟩
lemma d0V: e8 chR :=
  ⟨p8ok,rfl,rfl⟩
def chS: Bucket:= ⟨16800,0,[]⟩
lemma d0W: e8 chS :=
  ⟨p8ok,rfl,rfl⟩
def chT: Bucket:= ⟨16804,0,[]⟩
lemma d0X: e8 chT :=
  ⟨p8ok,rfl,rfl⟩
def chU: Bucket:= ⟨16992,0,[]⟩
lemma d0Y: e8 chU :=
  ⟨p8ok,rfl,rfl⟩
def bwM: List Bucket:= [chB,chC,chD,chE,chF,chG,chH,chI,chJ,chK,chL,chM,chN,chO,chP,chQ,chR,chS,chT,chU]
def cgS: Nat:= (0x1 <<< 16992) ||| (0x1100000147 <<< 16768) ||| (0x150055010702 <<< 16520)
lemma d05: cgS= w6 (bwM.map Bucket.u):= p8ok
lemma ciF {b: Bucket} (hb: b ∈ bwM): e8 b:= by
  simp only [bwM,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d0F
  · exact d0G
  · exact d0H
  · exact d0I
  · exact d0J
  · exact d0K
  · exact d0L
  · exact d0M
  · exact d0N
  · exact d0O
  · exact d0P
  · exact d0Q
  · exact d0R
  · exact d0S
  · exact d0T
  · exact d0U
  · exact d0V
  · exact d0W
  · exact d0X
  · exact d0Y
end jE
namespace jE
def bi5: List (Nat × Nat):= [(69,2765),(71,4853),(77,7061),(101,8669),(2117,12456),(2125,12480)]
private lemma byc :
    aZ 146 bi5= true:= p8ok
def dnk: Bucket:= ⟨146,surface [(0,0x20000020a00000000000000000),(16,0x20200000000000000000)],bi5⟩
lemma dGt: e8 dnk:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 146 (bi5)= true
    exact byc
def bi6: List (Nat × Nat):= (aV.pairs 12 14 22 0xc3d211710c843c4f2097154823c372036d578059f8e00e1f506587c418dbad04d4c3411cae5045439410dba902b4c2409d0e10252b8408c5ed00d17a402c25900701f4014079003)
private lemma byd :
    aZ 150 bi6= true:= p8ok
def bi7: List (Nat × Nat):= (aV.pairs 14 14 13 0xc612843c602825c5a2805c5b2803c542045c4e2043c48202bc422025c3c2023c36200b9fae005b57e003c49084d)
private lemma bye :
    aZ 150 bi7= true:= p8ok
def dnl: Bucket:= ⟨150,surface [(0,0x28000020a8000008a8000028a8),(16,0x20280000002800002028),(64,0x280000082800000828),(80,0x80000002000000028)],bi6 ++ bi7⟩
lemma dGu: e8 dnl:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 150 (bi6 ++ bi7)= true
    simp only [g5,Z4,
      byd,bye]
def dnm: Bucket:= ⟨152,0,[]⟩
lemma dGv: e8 dnm :=
  ⟨p8ok,rfl,rfl⟩
def dnn: Bucket:= ⟨153,0,[]⟩
lemma dGw: e8 dnn :=
  ⟨p8ok,rfl,rfl⟩
def dno: Bucket:= ⟨160,0,[]⟩
lemma dGx: e8 dno :=
  ⟨p8ok,rfl,rfl⟩
def bi8: List (Nat × Nat):= (aV.pairs 11 14 9 0x191454cc842a563f15231e0a8b8e4541c660e1636070325828b920141)
private lemma byf :
    aZ 161 bi8= true:= p8ok
def dnp: Bucket:= ⟨161,surface [(2,0x220000000000000000),(3,0x50000000000000000),(10,0x15220000000000000000)],bi8⟩
lemma dGy: e8 dnp:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 161 (bi8)= true
    exact byf
def bi9: List (Nat × Nat):= (aV.pairs 12 14 22 0xd143313438cc0d1a3133420c4ad0231273f0c48cf031173d8c44cea310b378c41ce431033608cccd2232b3308c9cc623233008c5cba23072d084dcae21272a0845ca2210f270841)
private lemma byg :
    aZ 162 bi9= true:= p8ok
def dnq: Bucket:= ⟨162,surface [(16,0x222a0000000000000000),(17,0x17220000000000000000),(24,0x17370000000000000000),(25,0x110000000000000000)],bi9⟩
lemma dGz: e8 dnq:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 162 (bi9)= true
    exact byg
def bic: List (Nat × Nat):= (aV.pairs 11 14 22 0x3630a91b0c546d802a2ebd15135d0a85adc541d682a06b114b3570a49aac50ed502866a5141b510a0ba7c504d380e169906934b0319a4c186d200c26d8051725f2833d7905)
private lemma byh :
    aZ 163 bic= true:= p8ok
def bid: List (Nat × Nat):= (aV.pairs 12 14 22 0xe0a23078108c0dfe22b37e08a4df222377b088cde6221b780885dda221375084ddce2127720845dc2210f6f0841db6209715f80db73e0176a85a4da4161b678584d98153364854a)
private lemma byi :
    aZ 163 bid= true:= p8ok
def bie: List (Nat × Nat):= (aV.pairs 12 14 22 0xe8e3127a08c45e8831139f0c42e7631079c0c24e6a3033978c05e6430139609a4e522633930986e462613900905e3a23338d08cae2e23278a08c8e22231b8708c5e1623138408c2)
private lemma byj :
    aZ 163 bie= true:= p8ok
def bii: List (Nat × Nat):= (aV.pairs 12 14 16 0xee83613b88d4cedc3523b58d44ed03503b28d24ec43433af8d05eb83413ac8cc4eac3303a98ca4ea03217a68c84eee3133a50c4a)
private lemma byk :
    aZ 163 bii= true:= p8ok
def dnr: Bucket:= ⟨163,surface [(2,0x220000000000000020),(3,0x40000001000001050),(10,0x15770000101000005070),(11,0x1000000050),(16,0x222a0000002000002020),(17,0x17770000101000003070),(18,0x20),(19,0x1000001050),(24,0x16360000001000001030),(25,0x110000001000000030),(26,0x11110000001000001030),(27,0x10)],bic ++ bid ++ bie ++ bii⟩
lemma dGA: e8 dnr:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 163 (bic ++ bid ++ bie ++ bii)= true
    simp only [g5,Z4,
      byh,byi,byj,byk]
def dns: Bucket:= ⟨164,0,[]⟩
lemma dGB: e8 dns :=
  ⟨p8ok,rfl,rfl⟩
def bik: List (Nat × Nat):= (aV.pairs 12 14 22 0xf603113d50c42f4e3107d20c05f422333cf08caf362327cc08c5f2a2307c9088df1e2217c60883f122137c30849f062117c00843efa2107bd0825db8e08f14780db6de0167fb803)
private lemma byl :
    aZ 166 bik= true:= p8ok
def bim: List (Nat × Nat):= (aV.pairs 12 14 6 0xf783313dc8c85f7e3133db0c4af663127d68c45)
private lemma bym :
    aZ 166 bim= true:= p8ok
def dnt: Bucket:= ⟨166,surface [(16,0x222a0000002800002028),(17,0x16220000000000002028),(24,0x16360000000000000020),(25,0x100000000000000020)],bik ++ bim⟩
lemma dGC: e8 dnt:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 166 (bik ++ bim)= true
    simp only [g5,Z4,
      byl,bym]
def bio: List (Nat × Nat):= (aV.pairs 15 14 8 0xfa822307d111123e708883f2c4440fae20607c810187e108093f144041)
private lemma byn :
    aZ 168 bio= true:= p8ok
def dnu: Bucket:= ⟨168,surface [(128,0x2000002020000000000000000),(129,0x10000000000000000),(136,0x1000001030000000000000000)],bio⟩
lemma dGD: e8 dnu:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 168 (bio)= true
    exact byn
def dnv: Bucket:= ⟨169,0,[]⟩
lemma dGE: e8 dnv :=
  ⟨p8ok,rfl,rfl⟩
def dnw: Bucket:= ⟨170,0,[]⟩
lemma dGF: e8 dnw :=
  ⟨p8ok,rfl,rfl⟩
def dnx: Bucket:= ⟨172,0,[]⟩
lemma dGG: e8 dnx :=
  ⟨p8ok,rfl,rfl⟩
def biq: List (Nat × Nat):= [(65,1949),(73,6269),(97,8065),(16449,16104),(16457,16080),(16481,16128)]
private lemma byo :
    aZ 176 biq= true:= p8ok
def dnA: Bucket:= ⟨176,surface [(0,0x2000002020000000000000000),(128,0x2000002020000000000000000)],biq⟩
lemma dGH: e8 dnA:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 176 (biq)= true
    exact byo
def bir: List (Nat × Nat):= (aV.pairs 12 14 14 0xfde2137f60849fd22117f30843fc62106255065882418df990616fd41358ad0494d5411cb2d045445410c7cd041)
private lemma byp :
    aZ 178 bir= true:= p8ok
def dnB: Bucket:= ⟨178,surface [(0,0x2a000022aa0000000000000000),(16,0x222a0000000000000000)],bir⟩
lemma dGI: e8 dnB:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 178 (bir)= true
    exact byp
def biu: List (Nat × Nat):= (aV.pairs 7 14 15 0x447b96221c6fd8e16f766b12b2533d8e58ac543f618f6b05bc156990a72be518c022c2a10e04883)
private lemma byq :
    aZ 180 biu= true:= p8ok
def dnC: Bucket:= ⟨180,surface [(0,0x2a000022aa0000088800000888)],biu⟩
lemma dGJ: e8 dnC:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 180 (biu)= true
    exact byq
def biv: List (Nat × Nat):= [(65,2021),(73,6341),(97,8137),(16449,16296),(16457,16272),(16481,16320)]
private lemma byr :
    aZ 184 biv= true:= p8ok
def dnD: Bucket:= ⟨184,surface [(0,0x2000002020000000000000000),(128,0x2000002020000000000000000)],biv⟩
lemma dGK: e8 dnD:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 184 (biv)= true
    exact byr
def dnM: Bucket:= ⟨224,0,[]⟩
lemma dGL: e8 dnM :=
  ⟨p8ok,rfl,rfl⟩
def biG: List (Nat × Nat):= (aV.pairs 15 15 10 0x80110185ff840497fb90105ffa40297fb10084ff0806131ba01243fe804131b200a43fc8021)
private lemma bys :
    aZ 240 biG= true:= p8ok
def dnN: Bucket:= ⟨240,surface [(0,0x2000002020000020200000000),(128,0x2000002020000020200000000)],biG⟩
lemma dGM: e8 dnN:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 240 (biG)= true
    exact bys
def ciI: List Bucket:= [dnk,dnl,dnm,dnn,dno,dnp,dnq,dnr,dns,dnt,dnu,dnv,dnw,dnx,dnA,dnB,dnC,dnD,dnM,dnN]
def cTN: Nat:= 0x10001000000000115175f0344000000000000000000000000000000000000
lemma dlS: cTN= w6 (ciI.map Bucket.u):= p8ok
lemma cCT {b: Bucket} (hb: b ∈ ciI): e8 b:= by
  simp only [ciI,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dGt
  · exact dGu
  · exact dGv
  · exact dGw
  · exact dGx
  · exact dGy
  · exact dGz
  · exact dGA
  · exact dGB
  · exact dGC
  · exact dGD
  · exact dGE
  · exact dGF
  · exact dGG
  · exact dGH
  · exact dGI
  · exact dGJ
  · exact dGK
  · exact dGL
  · exact dGM
end jE
namespace jE
def cif: Bucket:= ⟨17288,0,[]⟩
lemma d1j: e8 cif :=
  ⟨p8ok,rfl,rfl⟩
def aGv: List (Nat × Nat):= [(4136,21497),(4232,28913),(5128,28917),(20520,44825)]
private lemma b80 :
    aZ 17536 aGv= true:= p8ok
def cig: Bucket:= ⟨17536,surface [(32,0x10000000000),(33,0x100),(40,0x100),(160,0x10000000000)],aGv⟩
lemma d1k: e8 cig:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17536 (aGv)= true
    exact b80
def aGw: List (Nat × Nat):= [(4136,21521),(4232,28829),(5128,28837),(12328,24521)]
private lemma b81 :
    aZ 17540 aGw= true:= p8ok
def cih: Bucket:= ⟨17540,surface [(32,0x10000000000),(33,0x100),(40,0x100),(96,0x10000000000)],aGw⟩
lemma d1l: e8 cih:= by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change aZ 17540 (aGw)= true
    exact b81
def cii: Bucket:= ⟨17568,0,[]⟩
lemma d1m: e8 cii :=
  ⟨p8ok,rfl,rfl⟩
def cij: Bucket:= ⟨17572,0,[]⟩
lemma d1n: e8 cij :=
  ⟨p8ok,rfl,rfl⟩
def cik: Bucket:= ⟨17664,0,[]⟩
lemma d1o: e8 cik :=
  ⟨p8ok,rfl,rfl⟩
def cil: Bucket:= ⟨17665,0,[]⟩
lemma d1p: e8 cil :=
  ⟨p8ok,rfl,rfl⟩
def cim: Bucket:= ⟨17667,0,[]⟩
lemma d1q: e8 cim :=
  ⟨p8ok,rfl,rfl⟩
def cio: Bucket:= ⟨17668,0,[]⟩
lemma d1r: e8 cio :=
  ⟨p8ok,rfl,rfl⟩
def cip: Bucket:= ⟨17669,0,[]⟩
lemma d1s: e8 cip :=
  ⟨p8ok,rfl,rfl⟩
def ciq: Bucket:= ⟨17696,0,[]⟩
lemma d1t: e8 ciq :=
  ⟨p8ok,rfl,rfl⟩
def cit: Bucket:= ⟨17700,0,[]⟩
lemma d1u: e8 cit :=
  ⟨p8ok,rfl,rfl⟩
def ciu: Bucket:= ⟨17728,0,[]⟩
lemma d1v: e8 ciu :=
  ⟨p8ok,rfl,rfl⟩
def civ: Bucket:= ⟨17730,0,[]⟩
lemma d1w: e8 civ :=
  ⟨p8ok,rfl,rfl⟩
def ciw: Bucket:= ⟨17732,0,[]⟩
lemma d1x: e8 ciw :=
  ⟨p8ok,rfl,rfl⟩
def cix: Bucket:= ⟨17734,0,[]⟩
lemma d1y: e8 cix :=
  ⟨p8ok,rfl,rfl⟩
def ciy: Bucket:= ⟨17792,0,[]⟩
lemma d1z: e8 ciy :=
  ⟨p8ok,rfl,rfl⟩
def ciz: Bucket:= ⟨17796,0,[]⟩
lemma d1A: e8 ciz :=
  ⟨p8ok,rfl,rfl⟩
def ciA: Bucket:= ⟨18240,0,[]⟩
lemma d1B: e8 ciA :=
  ⟨p8ok,rfl,rfl⟩
def bwO: List Bucket:= [cif,cig,cih,cii,cij,cik,cil,cim,cio,cip,ciq,cit,ciu,civ,ciw,cix,ciy,ciz,ciA]
def cgU: Nat:= (0x1 <<< 18240) ||| (0x110000000000000055000000110000003b00000000000000000000001100000011 <<< 17536) ||| (0x1 <<< 17288)
lemma d07: cgU= w6 (bwO.map Bucket.u):= p8ok
lemma ciH {b: Bucket} (hb: b ∈ bwO): e8 b:= by
  simp only [bwO,ZC,ZB,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1j
  · exact d1k
  · exact d1l
  · exact d1m
  · exact d1n
  · exact d1o
  · exact d1p
  · exact d1q
  · exact d1r
  · exact d1s
  · exact d1t
  · exact d1u
  · exact d1v
  · exact d1w
  · exact d1x
  · exact d1y
  · exact d1z
  · exact d1A
  · exact d1B
end jE
end
section
section
open dD dM dM.Num
namespace fD
def bID: List (List Nat):= [[5869],[5773],[5871],[5821],[5045],[3]]
lemma cKZ: c8 bR 954 bsl bs3 bID= true:= p8ok
def e2M: cO bR aP 954 :=
  ⟨13073,11333,bsl,bs3,bID,bM2,bLJ,cKZ⟩
def bIE: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x100180040060010008004002001000800400600100080067736bc9d9000c002003000cf06788001b774ed0006001000800c0076ec00180067553a1
lemma cL0: c8 bR 954 bsm cxc bIE= true:= p8ok
def e2N: cO bR aP 954 :=
  ⟨13141,8261,bsm,cxc,bIE,bM3,cAQ,cL0⟩
def bIF: List (List Nat):= [[5865],[5886],[5894],[5902],[5910],[5918],[5788],[5074],[5510]]
lemma cL1: c8 bR 954 bsn bsH bIF= true:= p8ok
def e2O: cO bR aP 954 :=
  ⟨13242,19525,bsn,bsH,bIF,bM4,bMn,cL1⟩
def bIG: List (List Nat):= aE.grid 1 13 51 0x7ffffffffffff 0x2a440060070020022dac9bf0018012ab13a4b615aeed6f6b39c35a32a0f68ba7ddbae697683b404f26afb3c0abacef276f3b39d6d5baad9569ab35a52d23687b3cd9e2ce95839e7dc6ee2770bb81dbeedcd699
lemma cL2: c8 bR 954 bso cvp bIG= true:= p8ok
def e2P: cO bR aP 954 :=
  ⟨13243,3141,bso,cvp,bIG,bM5,cz7,cL2⟩
def bIH: List (List Nat):= aE.grid 1 13 189 0x1fffffffffffffffffffffffffffffffffffffffffffffff 0x30008004006001000800c0020015812b2952ea81001800e786003001800e770003001cec4006003b750010009572002001000956700200100095610025b5400600300180100080044ef275e75355d4e326bc0060040018012d7d6bab5b5abd2d496049423a2a8d392000800400200142e4e35072001000800c0020014128004002003001800c0073849c10004003509000d41400263fa818004c380010008004c100010020004008004a7c80129ee004000cd36692001000800486241f001800c0080040018012cfb4ef99dcce69db67a0018010008003b37d9b55873c7556d5eeaf53c653d55e277f3be9dd4ed94593b0ab855b6ad5565ab04eb2741554aa15a4e7156929c45a3a6f9689a7fd3f6d11684b3ad9c560f3c2abb55d275d6959c7d40acff5809e65c62e21708b805be2dc7696
lemma cL3: c8 bR 954 bsp e9K bIH= true:= p8ok
def e2Q: cO bR aP 954 :=
  ⟨13311,69,bsp,e9K,bIH,bM6,dDW,cL3⟩
def bII: List (List Nat):= [[3],[5940],[5842],[5922],[7],[7],[7],[1],[7],[3],[7],[1],[3],[1],[1],[3],[3]]
lemma cL4: c8 bR 954 bsq btd bII= true:= p8ok
def e2R: cO bR aP 954 :=
  ⟨15906,19969,bsq,btd,bII,bM7,bMS,cL4⟩
def bIJ: List (List Nat):= [[5944],[5926],[3],[7],[5029],[3],[5834],[7],[7],[1],[7],[3],[7],[1],[3],[7],[1],[5465],[1],[3],[3]]
lemma cL5: c8 bR 954 bsr awL bIJ= true:= p8ok
def e2S: cO bR aP 954 :=
  ⟨15907,3585,bsr,awL,bIJ,bM8,ax4,cL5⟩
def bIK: List (List Nat):= [[5269],[5705],[1],[5],[1],[1],[3598],[1],[5],[5],[5],[1],[5],[5],[1],[3140],[1],[1],[4765],[1],[1]]
lemma cL6: c8 bR 954 bss bsc bIK= true:= p8ok
def e2T: cO bR aP 954 :=
  ⟨15941,12801,bss,bsc,bIK,bM9,bLT,cL6⟩
def bIL: List (List Nat):= [[5],[1],[1],[5948],[5855],[5712],[4796],[5239],[5],[5613],[1],[5],[5681],[5],[1],[1],[1]]
lemma cL7: c8 bR 954 bst btt bIL= true:= p8ok
def e2U: cO bR aP 954 :=
  ⟨16008,23553,bst,btt,bIL,bMa,bN8,cL7⟩
def bIM: List (List Nat):= [[5],[5126],[5],[5628],[1],[1],[5936],[5252],[5292],[5876],[5],[4828],[1],[1],[1],[5],[1]]
lemma cL8: c8 bR 954 bsu btJ bIM= true:= p8ok
def e2V: cO bR aP 954 :=
  ⟨16144,27649,bsu,btJ,bIM,bMb,bNn,cL8⟩
def bIN: List (List Nat):= aE.grid 1 13 108 0xfffffffffffffffffffffffffff 0x6618006bf4001000d7ac002c3c002801400a005004d7a00135e3004d75c0133fe001800c0135c2add5cba954009a5300240093ec004d282ca964eb90562400e0070043a34003482b2f51d4002e060028014013472004d1a6c52009b115124008009a1ed0cee75732a09802282140dafed02e8115f8af9d7babbf402ae9dcb2b615aab94d8f691147fa3e58e6c6f47bb19d1be8cb45fba15152c3d73f9785d22e895859e8dc76e2b70db82dbf6dd169b
lemma cL9: c8 bR 954 bsw bsA bIN= true:= p8ok
def e2W: cO bR aP 954 :=
  ⟨16314,19457,bsw,bsA,bIN,bMc,bMg,cL9⟩
def bIO: List (List Nat):= aE.grid 1 13 156 0xfffffffffffffffffffffffffffffffffffffff 0x65d0005866005004d7980135e0004800c0133fb001800c0135bf00380240134a3b2d80240093e9004d274013651ac3801c00e0087422a2c00200700437f5372003002555e746003002801c013470004d19ac4d68a004d87c008004004d0ead04008a0880219a140e001b24e812007001800ebed40400380040035f1a018010002003001800c0095dda00800eb9e007001800eb6372aad7569ab477270025c92790e9aabe58ec0074869dd801c00763a0020012ad6e44b1ad1e6c680080040010008008000801000946da31d16e8b1740b485142c3a004b4350e2e7a00800259dece773697357fabdf480a3edd2ae8d5829e75c6ae2570ab815beadcb698
lemma cLa: c8 bR 954 bsx cvh bIO= true:= p8ok
def e2X: cO bR aP 954 :=
  ⟨16315,3073,bsx,cvh,bIO,bMd,cz0,cLa⟩
def bIP: List (List Nat):= aE.grid 1 13 360 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x8004002001000800400200900080240060010020004002004001800c006003001800c006003000800c002aff56380054fc001001800c00600300180040060040020010008004002000c00600300200100089db00080040029c34d6000c008003001800c0020030018024012001000802400200300180040020090020010002009004800c006004001800c006003001800c006003001800c0060040008005990001000b2c0002003000800400200100180040035f50008004006001000b182be00010008004002c48000800c00200100080240120090008024012009000800c00200100080240120090048004006001001800c0060030048024012003000800c0020010048004012009004802400200900480040080010048024012009004802401200400200100080090008004002003002002400200300080100080010008024006003001ab00002e925550004002001abccf154ef577001cef5cfb485000800c002001000a8a675ee65000800400356f0020010002001000d1e000200100080040080040008004008001aafceadc240010020004012009004802401200900080240120090018004012009004802400600900480240120090048024006003001802400200900480240020010048024012009000801000200400200100120090048024012004002001001200900480040080010018010012003004800c008004002000c0020010008004002001aff8006be8001004802401200900080240060030020024012009004800c0080010048006aff3cbb8bdc3ee0f6ffa44dbdedc547e0048024008009
lemma cLb: c8 bR 954 bsy dY4 bIP= true:= p8ok
def e2Y: cO bR aP 954 :=
  ⟨16383,1,bsy,dY4,bIP,bMe,bx3,cLb⟩
def bIQ: List (List Nat):= aE.grid 8 13 1 0xbd 0x100080040020050028004002005c9b0004003981cae6600002001000e564003935cbf801400a005002801400a00900080272b0009004e55801393c0008004013954ca9e5c329e009004e53b3339650048024002001c9d802729b964cb18027331997cb6800400a005002801400a005000800400397b000e627297979000e657309949000e60c003937cbc660b2ef993cc3800400a005002801400a005002801727000900480040139470048024013986000e64b2bc009cc880272bb9430008027285985004e5072e598e004802731b98ccb8800400a005002801728193fc9f64f72b795acabe5572df952ca8e5bb2fd962cbee65b31597cca665eb2c3960ca5657f329988ca4651b28b974cd0651333f973ccf667727399bccd65db317975cc8663f339950c9d65b32d796acb4e5a32cf966
lemma cLc: c8 bR 954 bsz bvb bIQ= true:= p8ok
def e2Z: cO bR aP 954 :=
  ⟨19456,32698,bsz,bvb,bIQ,bMf,bOK,cLc⟩
def bIR: List (List Nat):= aE.grid 7 13 1 0x6c 0xcd100073a0001000e7300039a1002801400a005004e72c0139ca004e7200139a8001800c0139c6ce2e79b380009cdf80240099a7004e6fb3b59d9cf1e70800e00700466900039bccede6e00039a300280140139b7004e6d73a8009ce9e6c4008009cd866bf3d19e7cd7002335b9acce8e6af3559cfce767373939a9ce3e7973899c3cf2676337b9bbcdd675f3ad9b9ceae6db3699b3cf566cb3a59e9cd2e7b33d79c1cd3678b3c39e0cefe77b3bb9dc
lemma cLd: c8 bR 954 bsA bsw bIR= true:= p8ok
def e31: cO bR aP 954 :=
  ⟨19457,16314,bsA,bsw,bIR,bMg,bMc,cLd⟩
def bIS: List (List Nat):= [[9,6717,6703,6694,6713,6705,5,5,5,6714,6708,6715,6697,9,9,6709,6696,6716,6699,9,6710,6700,9,6711,6702,9,9,9,9,9,5,9,9,9,6706,6695,9,9,6707,9,5,5,5,5,5,9,5,5,9,9,9,5]]
lemma cLe: c8 bR 954 bsB btD bIS= true:= p8ok
def e32: cO bR aP 954 :=
  ⟨19464,23738,bsB,btD,bIS,bMh,bNh,cLe⟩
def bIT: List (List Nat):= [[6734,6732,6719,6724,6726,6723,6728,6729,9,9,6731,9,9,9,7,9,6735,6722,6721,9,6736,9,9,8,9,8,9]]
lemma cLf: c8 bR 954 bsC cwZ bIT= true:= p8ok
def e33: cO bR aP 954 :=
  ⟨19465,7354,bsC,cwZ,bIT,bMi,cAD,cLf⟩
def bIU: List (List Nat):= [[6761,6749,9,6759,6744,6738,6752,9,9,6753,9,6757,6750,6741,6751,6739,6742,9,9,6746,6754,6755,6747,9,9,9,9,9,9,5,9,5,6758,6745,5,9,5,9,6756,9,5,5,5,9,5,5,5,5,9,9,5,9]]
lemma cLg: c8 bR 954 bsD btS bIU= true:= p8ok
def e34: cO bR aP 954 :=
  ⟨19472,27962,bsD,btS,bIU,bMj,bNw,cLg⟩
def bIV: List (List Nat):= [[6778,6771,6763,6764,6774,6779,6780,6766,9,6775,6768,6769,9,9,6776,9,6772,9,9,9,8,9,7,9,9,7,9]]
lemma cLh: c8 bR 954 bsE bs7 bIV= true:= p8ok
def e35: cO bR aP 954 :=
  ⟨19473,11578,bsE,bs7,bIV,bMk,bLO,cLh⟩
def bIW: List (List Nat):= [[6781,6796,9,6814,6801,6815,6803,6804,6805,9,6807,6810,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,7,7,6798,6811,6799,6788,6812,6813,6789,6790,6800,6791,6802,6792,1,6793,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,8,6806,6782,6783,6808,6784,6809,6785,6786,1,6787,9,9,9,1,1,1,1],[6270,6281,9,6292,6282,6293,6283,6284,6285,9,6287,6290,7,7,9,9,9,9,9,9,9,9,9,3,9,9,3,9,7,7,7,7,7,7,3,6291,6277,6278,3,6279,3,6280,3,3,3,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,8,6286,6271,6272,6288,6273,6289,6274,6275,4,6276,9,9,9,9,9,9,6294],[6084,6095,9,6106,6096,6107,6097,6098,6099,9,6100,6102,9,8,9,9,9,9,9,9,9,9,9,9,9,9,4,9,7,7,8,6103,8,6089,6104,6105,6090,6091,4,6092,4,6093,3,6094,3,9,8,9,9,9,9,9,9,9,9,9,9,9,4,9,9,9,9,8,8,8,6085,4,6086,6101,6087,6088,4,4,9,9,9,9,9,9,6108],[6637,6652,9,6670,6657,6671,6659,6660,6661,9,6663,6666,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,5,5,6654,6667,6655,6644,6668,6669,6645,6646,6656,6647,6658,6648,3,6649,3,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,5,6662,6638,6639,6664,6640,6665,6641,6642,4,6643,5,5,5,9,9,9,5]]
lemma cLi: c8 bR 954 bsF btp bIW= true:= p8ok
def e36: cO bR aP 954 :=
  ⟨19490,20410,bsF,btp,bIW,bMl,bN4,cLi⟩
def bIX: List (List Nat):= [[6836,6817,6826,9,6818,6823,6827,6828,9,6829,9,9,6830,9,9,9,9,6831,6819,9,9,6832,9,9,6824,9,9,9,6821,6833,9,9,9,9,9,6822,9,6820,9,9,6825,9],[6315,6296,6305,9,6297,6302,6306,6307,9,6308,9,9,6309,9,9,9,9,6310,6298,9,9,6311,9,9,6303,9,9,9,6300,6312,9,9,9,9,9,6301,9,6299,9,9,6304,9],[6129,6110,6119,9,6111,6116,6120,6121,9,6122,9,9,6123,9,9,9,9,6124,6112,9,9,6125,9,9,6117,9,9,9,6114,6126,9,9,9,9,9,6115,9,6113,9,9,6118,9],[6692,6673,6682,9,6674,6679,6683,6684,9,6685,9,9,6686,9,9,9,9,6687,6675,9,9,6688,9,9,6680,9,9,9,6677,6689,9,9,9,9,9,6678,9,6676,9,9,6681,9]]
lemma cLj: c8 bR 954 bsG cw1 bIX= true:= p8ok
def e37: cO bR aP 954 :=
  ⟨19491,4026,bsG,cw1,bIX,bMm,czI,cLj⟩
def bIY: List (List Nat):= [[6910,6912,6913,6914,6915,6916,6906,6899,6905]]
lemma cLk: c8 bR 954 bsH bsn bIY= true:= p8ok
def e38: cO bR aP 954 :=
  ⟨19525,13242,bsH,bsn,bIY,bMn,bM4,cLk⟩
def bIZ: List (List Nat):= [[6897],[6346],[6947],[6959],[4278],[6083]]
lemma cLl: c8 bR 954 bsI cwo bIZ= true:= p8ok
def e39: cO bR aP 954 :=
  ⟨19533,4282,bsI,cwo,bIZ,bMo,cA4,cLl⟩
def bJ0: List (List Nat):= [[6903],[6971],[6983],[4312],[6162],[6269]]
lemma cLm: c8 bR 954 bsJ cxg bJ0= true:= p8ok
def e3a: cO bR aP 954 :=
  ⟨19541,8506,bsJ,cxg,bJ0,bMp,cAU,cLm⟩
def bJ1: List (List Nat):= aE.grid 1 13 17 0x1ffff 0x17de7bd5d861e5898baaebb75b5ac7c1363831b7b5ac01ec5f17b821
lemma cLn: c8 bR 954 bsK dB4 bJ1= true:= p8ok
def e3b: cO bR aP 954 :=
  ⟨19559,954,bsK,dB4,bJ1,bMq,cZq,cLn⟩
def bJ2: List (List Nat):= aE.grid 1 13 35 0x7ffffffff 0x4274010b84c02802203a009c148025ed575a0040025a48009ba75d96159b2bd8fec335c5acfbfceaf2fe9823888634b69f8c1c63e2d302f8e2
lemma cLo: c8 bR 954 bsL dAi bJ2= true:= p8ok
def e3c: cO bR aP 954 :=
  ⟨19567,186,bsL,dAi,bJ2,bMr,cYE,cLo⟩
def bJ3: List (List Nat):= aE.grid 1 13 35 0x7ffffffff 0x42fe048b5e0048025edb769003801f1cb75d003b55b198009004dd4766f80fc04ec435cdad3bfec33b581b4388ce06f1bb8d5da9e2df15d82b
lemma cLp: c8 bR 954 bsM dAD bJ3= true:= p8ok
def e3d: cO bR aP 954 :=
  ⟨19575,314,bsM,dAD,bJ3,bMs,cYZ,cLp⟩
def bJ4: List (List Nat):= aE.grid 1 13 62 0x3fffffffffffffff 0x217709900400200100085c08020011021bb32d6001301a004bd9c012007003dd8aeaf756003801daa6007004801c01200968f0026e97b33d93ec6f5bdacb8528023029b4b86e602f00f0c7d9fec22fed7f2d5c001c00e007c6762ff1878b0c564484010007
lemma cLq: c8 bR 954 bsN e9H bJ4= true:= p8ok
def e3e: cO bR aP 954 :=
  ⟨19583,58,bsN,e9H,bJ4,bMt,dDT,cLq⟩
def bJ5: List (List Nat):= [[7023,7017,9,7027,7012,7004,7016,9,7024,7018,7025,9,7006,7009,1,7019,1,7011,1,7020,9,9,7026,9,7021,9,7013,9,9,9,9,1,9,9,7014,9,7005,7010,9,9,9,9,1,1,1,1,9,1,9,1,1,1]]
lemma cLr: c8 bR 954 bsO btG bJ5= true:= p8ok
def e3f: cO bR aP 954 :=
  ⟨19584,23978,bsO,btG,bJ5,bMu,bNk,cLr⟩
def bJ6: List (List Nat):= [[7046,7040,7029,7045,7043,9,7032,7033,7037,7038,7039,9,7031,9,3,9,7041,9,9,9,7042,9,9,9,4,9,4]]
lemma cLs: c8 bR 954 bsP cx1 bJ6= true:= p8ok
def e3g: cO bR aP 954 :=
  ⟨19585,7594,bsP,cx1,bJ6,bMv,cAF,cLs⟩
def bJ7: List (List Nat):= [[9,5,9,9,9,1,5,9,1,1,9,9,5,9,9,9,9,9,8,9,9,8,9,9,9,9,9,9,9,9,9,9,4,4],[9,5,6714,6697,6708,6715,6699,6711,1,6702,6693,6712,6716,6706,6704,6701,5,5,5,9,5,5,9,5,9,9,9,9,9,9,9,9,4,4],[9,5,4445,4436,4439,4447,8,4441,1,4,4434,4444,4448,8,4,4437,9,9,8,9,9,8,8,4449,9,9,9,9,4,9,9,4,4,4],[9,5,7024,7007,7018,7025,7009,7019,1,7011,7003,7022,7026,7015,7014,7010,9,9,8,9,9,8,9,1,1,9,9,1,9,1,9,9,1,1]]
lemma cLt: c8 bR 954 bsQ btB bJ7= true:= p8ok
def e3h: cO bR aP 954 :=
  ⟨19592,23722,bsQ,btB,bJ7,bMw,bNf,cLt⟩
def bJ8: List (List Nat):= [[6726,6733,6728,6730,6731,9,6718,6735,8,8,9,9,9,9,6720,9,4,4],[4460,4,8,4461,4,9,4455,8,8,8,9,4,8,4,4456,9,4,4],[7035,7043,7037,7038,7039,9,7028,7044,8,8,9,9,9,9,7030,9,4,4],[9,9,9,9,9,9,9,9,8,8,9,9,9,9,9,9,4,4]]
lemma cLu: c8 bR 954 bsR cwX bJ8= true:= p8ok
def e3i: cO bR aP 954 :=
  ⟨19593,7338,bsR,cwX,bJ8,bMx,cAB,cLu⟩
def bJ9: List (List Nat):= [[6898],[6388],[7070],[4510],[7058],[6197]]
lemma cLv: c8 bR 954 bsS cwv bJ9= true:= p8ok
def e3j: cO bR aP 954 :=
  ⟨19653,4522,bsS,cwv,bJ9,bMy,cAa,cLv⟩
def bJa: List (List Nat):= aE.grid 1 13 17 0x1ffff 0x18348b3b690012d85be16c8b5e1199dc8c6931ed8f3d9742d3193b9d
lemma cLw: c8 bR 954 bsT cwm bJa= true:= p8ok
def e3k: cO bR aP 954 :=
  ⟨19661,4266,bsT,cwm,bJa,bMz,cA2,cLw⟩
def bJb: List (List Nat):= aE.grid 1 13 35 0x7ffffffff 0x60ba2ec0045e360c00080096ce0026eda009bafc39230a009ba98013071ae8d6ac65358514fdc763c71d3824c0eed571af7ffd8962e77358fa
lemma cLx: c8 bR 954 bsU dAL bJb= true:= p8ok
def e3l: cO bR aP 954 :=
  ⟨19687,426,bsU,dAL,bJb,bMA,cZ7,cLx⟩
def bJc: List (List Nat):= aE.grid 1 13 62 0x3fffffffffffffff 0x80040024608009171bb5001000982fc16002704e004002426c008004c0240700120096d0b65c012009004b608012009bb1dd60012d22004dd33615ae0d66e39e3438368c66e5a295b8a886e08b69b815d94ec761537f7d5d5fcf1dd8d0c62e3031658fe
lemma cLy: c8 bR 954 bsV dAe bJc= true:= p8ok
def e3m: cO bR aP 954 :=
  ⟨19695,170,bsV,dAe,bJc,bMB,cYA,cLy⟩
end fD
end
section
open dD dM dM.Num
namespace fD
def bJd: List (List Nat):= aE.grid 1 13 65 0x1ffffffffffffffff 0x40048024008bc35dfaee401382d5ae0024012633bb8371aededaa6cd1624012009004ddb801376b004dd9c00e007c71dd6daaa009004dd3d7ab1b18d6464773117ec194537719117c0ced4701b0ccda0ecd75c9ad1bfdec3b57cdb1c7c63bf1a78b5c1d60ab1f38eb
lemma cLz: c8 bR 954 bsW dAy bJd= true:= p8ok
def e3n: cO bR aP 954 :=
  ⟨19703,298,bsW,dAy,bJd,bMC,cYU,cLz⟩
def bJe: List (List Nat):= aE.grid 1 13 107 0x7ffffffffffffffffffffffffff 0x10008008004002000800400200200100090040024008004004001212a004004002001000880b80200120080040021b840080043699b3ad930040020010009004002001200900400240100090048021afc009004802000e0070040020010d50004001c01000868d80240100088d3c6237280088bcc51f7100080046d240110c2d9eecc6141b25d8cec18011adcd64802356cdb46d663df1d8007003801f19b8c2c5f62be36400888e00231d58fc
lemma cLA: c8 bR 954 bsX e9E bJe= true:= p8ok
def e3o: cO bR aP 954 :=
  ⟨19711,42,bsX,e9E,bJe,bMD,dDQ,cLA⟩
def bJf: List (List Nat):= [[7092,7095,7074,9,7085,7072,7091,7086,7083,9,1,7082,1,7080,9,9,7081,9,9,7087,1,7077,7079,7093,7076,7088,7078,9,9,7089,9,9,9,9,9,1,9,9,7090,9,9,1,9,1,1,1,1,9,9,1,1,1]]
lemma cLB: c8 bR 954 bsY btV bJf= true:= p8ok
def e3p: cO bR aP 954 :=
  ⟨19712,28082,bsY,btV,bJf,bME,bNz,cLB⟩
def bJg: List (List Nat):= [[7100,7114,7097,7111,7108,7112,9,7109,4,9,7110,9,7102,7103,7104,9,9,9,7105,9,7106,9,3,9,3,9,9]]
lemma cLC: c8 bR 954 bsZ bs9 bJg= true:= p8ok
def e3q: cO bR aP 954 :=
  ⟨19713,11698,bsZ,bs9,bJg,bMF,bLQ,cLC⟩
def bJh: List (List Nat):= [[9,6739,6760,6752,6748,6750,6757,6741,1,6758,6755,6743,6737,6745,5,6756,3,5,5,9,9,5,5,5,9,9,9,9,9,3,9,9,5,9],[9,4581,4594,4585,3,7,4590,7,1,4591,4587,4582,4580,3,5,4588,3,9,7,9,9,9,9,7,9,9,7,3,9,3,9,3,4595,9],[9,7073,7094,7086,7082,7084,7091,7076,1,7093,7088,7077,7071,7078,5,7090,1,9,7,9,9,9,9,7,9,1,9,9,1,1,9,9,1,1],[9,9,9,9,9,9,1,5,1,5,9,9,9,1,5,9,3,9,7,9,9,9,9,7,9,9,9,9,9,3,9,9,9,9]]
lemma cLD: c8 bR 954 bt0 btQ bJh= true:= p8ok
def e3r: cO bR aP 954 :=
  ⟨19728,27954,bt0,btQ,bJh,bMG,bNu,cLD⟩
def bJi: List (List Nat):= [[9,9,9,9,9,9,9,9,7,7,9,9,9,9,9,3,3,9],[6777,6766,6779,6768,6770,6762,6772,9,7,7,6773,9,9,9,9,3,3,9],[3,4604,7,7,4605,4601,3,9,7,7,4606,9,7,3,9,3,3,3],[7111,7099,7113,7102,7103,7096,7104,9,7,7,7107,9,9,9,9,3,3,9]]
lemma cLE: c8 bR 954 bt1 bs5 bJi= true:= p8ok
def e3s: cO bR aP 954 :=
  ⟨19729,11570,bt1,bs5,bJi,bMH,bLL,cLE⟩
def bJj: List (List Nat):= [[6904],[6217],[7138],[7126],[4656],[6408]]
lemma cLF: c8 bR 954 bt2 cxj bJj= true:= p8ok
def e3t: cO bR aP 954 :=
  ⟨19781,8626,bt2,cxj,bJj,bMI,cAX,cLF⟩
def bJk: List (List Nat):= aE.grid 1 13 17 0x1ffff 0x9604e41d7bb1f9c3e490f09b848df0c8bb7ab81186bed1b675af6
lemma cLG: c8 bR 954 bt3 cxe bJk= true:= p8ok
def e3u: cO bR aP 954 :=
  ⟨19797,8498,bt3,cxe,bJk,bMJ,cAS,cLG⟩
def bJl: List (List Nat):= aE.grid 1 13 35 0x7ffffffff 0xc006009c81800dbb2009bba64040132175fa5d821ca009baa482307db13d74eb5a3c3800de9642f587226def611b1bd8d8dab62eb03d84f
lemma cLH: c8 bR 954 bt4 dAN bJl= true:= p8ok
def e3v: cO bR aP 954 :=
  ⟨19815,434,bt4,dAN,bJl,bMK,cZ9,cLH⟩
def bJm: List (List Nat):= aE.grid 1 13 65 0x1ffffffffffffffff 0xc1a5fd2fbc01200900480240118280042e0c0120094285ddeeec0030049dcc012009004800dbad775bb8b749b998ffbb25d64012d23004dd3759d23d600c8e2441bdac25e10a4211ddde7443f69d816d956c7b617ae1855dfe3576de8c82e34718d8b3c27610321b8e1
lemma cLI: c8 bR 954 bt5 dAg bJm= true:= p8ok
def e3w: cO bR aP 954 :=
  ⟨19823,178,bt5,dAg,bJm,bML,cYC,cLI⟩
def bJn: List (List Nat):= aE.grid 1 13 62 0x3fffffffffffffff 0x180d2155f9002640a0095ed002401200985f2d76046009004800c0060030018024006003c815dcb201768001800f1c975c001800f196009004dd42481223dee6113079bd08efc463035b52d9b603a19bb42c046b4aff9b0fd72eaff2138dcc6a62db15b853
lemma cLJ: c8 bR 954 bt6 dAB bJn= true:= p8ok
def e3x: cO bR aP 954 :=
  ⟨19831,306,bt6,dAB,bJn,bMM,cYX,cLJ⟩
def bJo: List (List Nat):= aE.grid 1 13 107 0x7ffffffffffffffffffffffffff 0x1d82cc025fb2fac0120090048024012bd6004802401200900480200110b85bf002203eb56004802400e007003801c00e003003800c00e007003801c006007003801c00e007001800c00e007003801c00e003001801c00e007003800c006007003801c00e007003801c00ec0c5fe48cf095841dec486a4171d9de60023027b4ac03602a189b3ed99428b64db1ad83dfd75bbacad5b801c00e007003801c00e007003801e48983f88f001c00f851
lemma cLK: c8 bR 954 bt7 e9G bJo= true:= p8ok
def e3y: cO bR aP 954 :=
  ⟨19839,50,bt7,e9G,bJo,bMN,dDS,cLK⟩
def bJp: List (List Nat):= aE.grid 1 13 62 0x3fffffffffffffff 0x800490b2fce40e00900200123091755e280100090e3004800c007778004800c006009001b7600077736cd8026ed8009baf0026ea525100248977bb845c1eef4706f193dccee37039b54d6a5ffb623ae7d60800c006003c8563c31d18d6c5c4934008003
lemma cLL: c8 bR 954 bt8 dAJ bJp= true:= p8ok
def e3z: cO bR aP 954 :=
  ⟨19943,418,bt8,dAJ,bJp,bMO,cZ5,cLL⟩
def bJq: List (List Nat):= aE.grid 1 13 107 0x7ffffffffffffffffffffffffff 0x100080040020010008004002002400800400200123000048b780100080040048010008004002001001200400180100080040020024012004002001000800400180100080090048010006dd40023741b940046cfb6540120040048011b0000900480100080046900024009b09002639800923500200137b321d9076f36315b950026e26217b4c0026ca214fb1cd6f8013599ab9001b7b80060036f2e4131db8cfc6262c64a524800200132198fd
lemma cLM: c8 bR 954 bt9 dAd bJq= true:= p8ok
def e3A: cO bR aP 954 :=
  ⟨19951,162,bt9,dAd,bJq,bMP,cYz,cLM⟩
def bJr: List (List Nat):= aE.grid 1 13 107 0x7ffffffffffffffffffffffffff 0x10012009602484d7e0009901af6001200900480240080090048011782bbd5db80256b4009004800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006c24002610f7b7221c1def3d7a51a98c76e5f06317cdc5c453031b50c064327681b34bfd6c375c7ad0d5e800c006003001800c006003001800e4a924ac1c800c007852
lemma cLN: c8 bR 954 bta dAx bJr= true:= p8ok
def e3B: cO bR aP 954 :=
  ⟨19959,290,bta,dAx,bJr,bMQ,cYT,cLN⟩
def bJs: List (List Nat):= [[5,1,7151,7141,7147,1,7139,1,7140,1,5,5,7145,7146,1,5,5,7148,7149,1,5,7150,5,1,1,5,1,1,1,1,1,5,1,1,1,1,1]]
lemma cLO: c8 bR 954 btb bv8 bJs= true:= p8ok
def e3C: cO bR aP 954 :=
  ⟨19968,32290,btb,bv8,bJs,bMR,bOH,cLO⟩
def bJt: List (List Nat):= [[3,7161,7159,7160,7,7,7,1,7,3,7,1,3,1,1,3,3]]
lemma cLP: c8 bR 954 btd bsq bJt= true:= p8ok
def e3D: cO bR aP 954 :=
  ⟨19969,15906,btd,bsq,bJt,bMS,bM7,cLP⟩
def bJu: List (List Nat):= [[3,7,3,3,5,7,4,5,5,3],[7,1,9,6797,8,9,1,9,1,1],[3,9,3,3,8,9,4,9,6294,3],[3,6010,3,3,4,4,4,6009,6011,3],[5,8,8,4,4,4,4,5,5,3],[7,9,9,4,4,4,4,9,6108,3],[4,1,4,4,4,4,1,4,1,1],[5,9,9,6653,5,9,4,5,5,3],[5,1,7144,7142,5,7143,1,5,1,1],[3,1,3,3,3,3,1,3,1,1]]
lemma cLQ: c8 bR 954 bte bte bJu= true:= p8ok
def e3E: cO bR aP 954 :=
  ⟨20002,20002,bte,bte,bJu,bMT,bMT,cLQ⟩
def bJv: List (List Nat):= [[7,9,8,9,6816,3,9,3,3,1],[3,9,8,3,3,3,9,9,4,6313],[7,7,4,8,4,3,4,8,4,5],[3,7,7,3,3,3,7,7,4,5],[7,7,7,9,6672,3,9,9,4,5],[7,7,7,7154,7152,3,7153,3,3,1],[3,6012,4,3,3,3,4,6013,4,6014],[7,9,4,9,4,3,4,9,4,6127],[4,4,4,4,4,3,4,3,3,1],[3,3,3,3,3,3,3,3,3,1]]
lemma cLR: c8 bR 954 btf cvV bJv= true:= p8ok
def e3F: cO bR aP 954 :=
  ⟨20003,3618,btf,cvV,bJv,bMU,czC,cLR⟩
def bJw: List (List Nat):= [[7166],[6236],[6422],[7171],[6908],[4768]]
lemma cLS: c8 bR 954 btg bsd bJw= true:= p8ok
def e3G: cO bR aP 954 :=
  ⟨20037,12834,btg,bsd,bJw,bMV,bLU,cLS⟩
def bJx: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x3001ca5c008003001bdb80080030024398006003001800c006003001ec535d5c00d6b800c008004d62000c008004dfd800c007b57002000c006004
lemma cLT: c8 bR 954 bth dAW bJx= true:= p8ok
def e3H: cO bR aP 954 :=
  ⟨20071,546,bth,dAW,bJx,bMW,cZi,cLT⟩
def bJy: List (List Nat):= [[6437,6436,4,6435,6438,6434,8],[4793,4792,4,4788,4795,4786,8],[4,4,1,1,1,4,4],[6714,6712,4,9,5,5,5],[8,8,4,8,5,5,4],[7024,7022,1,1,1,9,8],[7147,7146,1,1,1,5,5]]
lemma cLU: c8 bR 954 bti btu bJy= true:= p8ok
def e3I: cO bR aP 954 :=
  ⟨20104,23586,bti,btu,bJy,bMX,bN9,cLU⟩
def bJz: List (List Nat):= [[4,6444,6443,8],[4,4,4,4],[3,7156,7155,7],[4,6725,6720,7],[4,4736,4734,7],[3,4,4,4],[4,4,4,4],[3,7034,7030,8],[3,4779,4777,8],[4,4458,4456,8],[4,4783,4781,8]]
lemma cLV: c8 bR 954 btj cwT bJz= true:= p8ok
def e3J: cO bR aP 954 :=
  ⟨20105,7202,btj,cwT,bJz,bMY,cAx,cLV⟩
def bJA: List (List Nat):= aE.grid 1 13 36 0xfffffffff 0x200100080048b1ca9c00800400249f0008004001801c0090addfe6cb3641917d7770072280048cae4ab71f91e731e3d71e4e2e00263237372bd
lemma cLW: c8 bR 954 btk cw9 bJA= true:= p8ok
def e3K: cO bR aP 954 :=
  ⟨20173,4130,btk,cw9,bJA,bMZ,czQ,cLW⟩
def bJB: List (List Nat):= [[6255,6254,3,6253,6256,6252,7],[4826,4822,3,4820,4827,4818,7],[7,7,3,7,5,5,3],[6760,6756,3,9,5,5,5],[3,3,1,1,1,3,3],[7094,7090,1,1,1,9,7],[7150,7149,1,1,1,5,5]]
lemma cLX: c8 bR 954 btm btK bJB= true:= p8ok
def e3L: cO bR aP 954 :=
  ⟨20240,27682,btm,btK,bJB,bN1,bNo,cLX⟩
def bJC: List (List Nat):= [[3,6262,6261,7],[3,3,3,3],[3,7158,7157,7],[3,6773,6765,7],[3,4748,4746,7],[3,3,3,3],[3,4606,4602,7],[3,3,3,3],[3,7107,7098,7],[3,4811,4809,7],[3,4815,4813,7]]
lemma cLY: c8 bR 954 btn bs1 bJC= true:= p8ok
def e3M: cO bR aP 954 :=
  ⟨20241,11298,btn,bs1,bJC,bN2,bLH,cLY⟩
def bJD: List (List Nat):= aE.grid 1 13 36 0xfffffffff 0x1c7d658e003001800c006003001ca20010004001800f671810c2ef009917874c2d613308f227001ef4d969bdfc346ff619faf4001800f6892dd
lemma cLZ: c8 bR 954 bto cxa bJD= true:= p8ok
def e3N: cO bR aP 954 :=
  ⟨20309,8226,bto,cxa,bJD,bN3,cAO,cLZ⟩
def bJE: List (List Nat):= aE.grid 3 13 81 0x4924924924924924924924924924924924924924924924924924924924924 0x2ef9f7d00010048024012001004802401200100480240120010028024012009002802401200900280240120096620011980cc6002001000800165632a1954cae642b205906c87c3661a70d586d639b1bd8e2c75c3300130c986762e31618b4c5e61e8021872c3fc2c00230ad8590028020010008004802401200900480240120090048024012009004802401200900480100120090048024012009004802401200900480240120090048024012009004802401200900480240120090048024012009004802401200900480240120090048024012009004802401200900480200120090048024012009001800c0060017473a24006e90001800c00600173cb9d5ceee7bbd080100077a272a3941ca4e56bc9001000779371d38d9c70e3c7143891c4ce2ac91647f241923c8e646800791d703b80800ee09bc4802000f78ac89644000f913bc1802000f784002801c00e007002801c00e00700480240120090048010006009004802401200900480240120090048024006009004802401200900480240120090048024012009004802401200900480240120090048024012009004802401200900480240120090048024012009004802000e009004802400e009c3ce1df0f187ac30617b0bf8610048024012009bdfdef2f7b7c0bdb5ecef697b7bd55e9ef517abc99e4c7265934bcdde62f3379cc97e4b725d9300048024012009978cbae5db2f357b2bb15e2af8
lemma cM0: c8 bR 954 btp bsF bJE= true:= p8ok
def e3O: cO bR aP 954 :=
  ⟨20410,19490,btp,bsF,bJE,bN4,bMl,cM0⟩
def bJF: List (List Nat):= [[3,3,3,3],[7,7,7,7],[2778,2773,2783,2786],[8,8,8,8],[4,4,4,4],[4835,4833,4839,4841],[9,9,9,9],[7,8,6028,6029],[6441,6440,8,4],[3650,3648,8,3654],[6036,8,6038,6039],[7,6051,6053,6054],[3,4,6061,6062],[3736,3734,3739,4],[6063,4,6065,6066],[3,6072,6074,6075],[9,9,9,9],[9,9,9,9],[9,9,9,9],[6259,6258,7,3],[3217,3215,7,3221],[3278,3276,3281,3],[3,9,9,9],[7,4,9,9],[3,8,9,9],[7,9,9,9],[7,8,9,9],[3,9,8,9],[9,9,8,9],[3,9,8,9],[3,9,8,9],[9,9,8,9],[3,4,9,9],[9,9,9,4],[3,8,9,9],[3,9,9,9],[9,9,9,9],[3,4,9,9],[7,9,9,4],[7,9,9,9],[7,9,9,4],[7,4,9,9],[7,9,9,9],[3,9,9,9],[9,9,9,9],[3,9,9,9],[3,4,9,9],[9,9,9,4],[7,7,5,7],[7,7,5,7],[3,4,6012,6013],[7,4,6016,6017],[7,6414,6415,4],[7,3572,3575,4],[3,8,6022,6023],[7,3577,3582,3584],[3,6424,8,6425],[3,3605,8,3608],[8,4,8,8],[3616,3614,8,3618],[3,3632,8,3636],[3,4,6031,6032],[3660,3658,3662,4],[4,4,4,4],[7,9,9,4],[3,3,3,3],[3,7,7,7],[3,4,6046,6047],[7,3695,3698,4],[3,3,3,3],[3,3,3,1],[3,3712,3717,3719],[3,3,3,1],[9,9,7,9],[9,9,7,4],[9,9,7,3],[9,4,9,9],[9,9,9,3],[9,8,9,3],[9,8,9,9],[9,9,8,3],[9,9,8,4],[9,9,8,3],[9,9,8,9],[9,8,9,3],[9,8,9,9],[9,9,9,3],[9,8,9,3],[9,8,9,9],[9,9,7,3],[9,4,7,9],[9,9,7,4],[9,4,7,9],[9,4,7,9],[9,9,7,9],[9,9,7,3],[9,9,7,9],[9,9,7,9],[9,4,9,9],[9,9,9,4],[9,9,9,3],[9,9,9,9],[9,4,9,9],[9,4,9,9],[9,9,9,9],[9,9,9,3],[7154,7153,7,3],[4730,4728,7,4],[4742,4740,7,3],[8,8,5,8],[3115,8,3117,3],[6228,8,6229,3],[3120,8,3124,3126],[4773,4771,8,3],[4,4,4,4],[3155,8,3157,3],[4805,4803,7,3],[3173,4,7,3175],[6242,4,7,6243],[3178,4,7,3181],[3197,3195,7,3199],[3236,3234,3238,3],[4,4,4,1],[3255,4,3259,3261]]
lemma cM1: c8 bR 954 btq cvn bJF= true:= p8ok
def e3P: cO bR aP 954 :=
  ⟨20411,3106,btq,cvn,bJF,bN5,cz5,cM1⟩
def bJG: List (List Nat):= aE.grid 1 13 246 P8.ze 0x8ca063c80125820040024a840080080044a0a4ec00400480100080040020024012004004802400800900200100080080040020008004002002001000900480100080040040020010004001800c006003001800c0080030020011c90e1c002000c006007001801c006004001800c0120040018010006007003800c008004003801c006003001801c00e003001800c00600300400240060030018024006003004800c006003001800c00e003003801000e003001b328008004659001191ac89c3880100100080040020009bffdfd3088008c0a00248c4008004debc862413bcb004469630db9300445df70e0080026d200110c0d9e6cc0009b2484f6c6360badbd646ad4006003001800c0060040018010008e94001800c006003003801000e003003801c0060040018020006008001b984006008001b8f8006e2cc93800c006007003800c0060030020010008007003801c00e003003801c006dec001800c00e0076d9000c006003003801c00e003003800e48d11a56733525f72f997bcbd65be00495f80224ad85074f001c0078fb
lemma cM2: c8 bR 954 btr e9C bJG= true:= p8ok
def e3Q: cO bR aP 954 :=
  ⟨20479,34,btr,e9C,bJG,bN6,dDO,cM2⟩
def bJH: List (List Nat):= [[7277,7278,5,1,1,7279,7282,5,7280,7272,1,5,5,7274,5,1,7281,1,7275,1,5,7276,1,5,1,1,1,5,5,1,1,1,1,1,1,1,1]]
lemma cM3: c8 bR 954 bts adY bJH= true:= p8ok
def e3R: cO bR aP 954 :=
  ⟨23552,32392,bts,adY,bJH,bN7,ajh,cM3⟩
def bJI: List (List Nat):= [[5,1,1,7291,7290,7289,7284,7286,5,7287,1,5,7288,5,1,1,1]]
lemma cM4: c8 bR 954 btt bst bJI= true:= p8ok
def e3S: cO bR aP 954 :=
  ⟨23553,16008,btt,bst,bJI,bN8,bMa,cM4⟩
def bJJ: List (List Nat):= [[7238,7237,4,7240,8,7241,7242],[7221,7220,4,7222,8,7223,7224],[4,4,1,4,4,1,1],[6813,6794,1,9,8,1,1],[7280,7272,1,5,5,1,1],[6669,6650,4,5,5,9,5],[8,8,4,5,4,8,5]]
lemma cM5: c8 bR 954 btu bti bJJ= true:= p8ok
def e3T: cO bR aP 954 :=
  ⟨23586,20104,btu,bti,bJJ,bN9,bMX,cM5⟩
def bJK: List (List Nat):= aE.grid 1 13 11 0x7ff 0x127cbc34e18eac8011c74bf870b7445c51
lemma cM6: c8 bR 954 btv awP bJK= true:= p8ok
def e3U: cO bR aP 954 :=
  ⟨23587,3720,btv,awP,bJK,bNa,ax8,cM6⟩
def bJL: List (List Nat):= [[7297],[6909],[5272],[7259],[7294],[7229]]
lemma cM7: c8 bR 954 btx bsh bJL= true:= p8ok
def e3V: cO bR aP 954 :=
  ⟨23621,12936,btx,bsh,bJL,bNb,bLY,cM7⟩
end fD
end
section
open dD dM dM.Num
namespace fD
def bJM: List (List Nat):= aE.grid 1 13 36 0xfffffffff 0x2001000800400270bafbbc2a0020010002004002001762baebd6c60078a5ac500271f38fe004c6fe367821b58c5df164009c4be02607f8b1c3e
lemma cM8: c8 bR 954 bty aU7 bJM= true:= p8ok
def e3W: cO bR aP 954 :=
  ⟨23655,648,bty,aU7,bJM,bNc,aCu,cM8⟩
def bJN: List (List Nat):= [[1,1,1,5,5,5,1,5,5,4],[1,1,1,4,4,5164,1,5168,5166,4],[1,1,1,9,8,9,1,9,9,4],[5,4,9,4,4,9,1,4449,9,4],[5,4,8,4,4,5,1,5,8,4],[5,6698,9,9,5,5,1,5,9,4],[1,1,1,1,1,1,1,1,1,1],[5,7273,9,7271,5,5,1,1,1,1],[5,7008,9,9,8,9,1,1,1,1],[4,4,4,4,4,4,1,1,1,1]]
lemma cM9: c8 bR 954 btz btz bJN= true:= p8ok
def e3X: cO bR aP 954 :=
  ⟨23688,23688,btz,btz,bJN,bNd,bNd,cM9⟩
def bJO: List (List Nat):= [[4,4,4,4],[6727,5,9,4],[1,4,4,4],[7285,5,7283,1],[7036,8,9,1],[1,5,5,4],[1,8,9,4],[4,4,4,4],[1,1,1,1],[4,4,4,1]]
lemma cMa: c8 bR 954 btA cwW bJO= true:= p8ok
def e3Y: cO bR aP 954 :=
  ⟨23689,7304,btA,cwW,bJO,bNe,cAA,cMa⟩
def bJP: List (List Nat):= [[9,9,9,9],[5,5,5,5],[9,7240,7236,7241],[9,5160,5158,5162],[9,7178,7177,7179],[1,7254,7252,7255],[5,5172,8,5174],[9,7192,7191,7193],[1,1,1,1],[1,5194,4,5196],[9,4966,4957,4971],[9,7222,7218,7223],[5,7263,7261,7264],[9,5273,8,5275],[9,5258,4,5260],[9,5188,5186,5190],[9,5,9,9],[9,5,9,9],[8,5,8,8],[9,9,9,9],[9,5,9,9],[8,5,8,8],[9,9,8,9],[9,5,7271,1],[9,9,9,1],[9,9,9,9],[9,9,9,9],[9,9,9,1],[9,9,4,9],[9,9,9,1],[9,9,9,9],[9,9,4,9],[4,4,4,1],[4,4,4,1]]
lemma cMb: c8 bR 954 btB bsQ bJP= true:= p8ok
def e3Z: cO bR aP 954 :=
  ⟨23722,19592,btB,bsQ,bJP,bNf,bMw,cMb⟩
def bJQ: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x2001000800900200240120080040020010009a214f878bbc32e1800100120090048024013c730048024013c2c9ae80100080099ab705c0100090040013824009a1300278a9325e04f018002004004002789e005
lemma cMc: c8 bR 954 btC cvz bJQ= true:= p8ok
def e41: cO bR aP 954 :=
  ⟨23723,3208,btC,cvz,bJQ,bNg,czg,cMc⟩
def bJR: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x280240120090028014012005002801400a005004d2840120099f6d2640120090048014012009004802401344ae0c002687dc14004d0d38bf3f1e078024013428e2b702b890005002801691dc3a9bbd1578c2009
lemma cMd: c8 bR 954 btD bsB bJR= true:= p8ok
def e42: cO bR aP 954 :=
  ⟨23738,19464,btD,bsB,bJR,bNh,bMh,cMd⟩
def bJS: List (List Nat):= aE.grid 1 13 81 0x1ffffffffffffffffffff 0x8004801400a0050028014012008002801400a00800480240120099f78020010008004002000800800480267ba009e178024012005002801400a005004d0900120090048010009351004f05401000800400200100080040010010008004002781c00900480278a7320e03f01400a0050040023873372a288024011c0de268016921c62
lemma cMe: c8 bR 954 btE cvj bJS= true:= p8ok
def e43: cO bR aP 954 :=
  ⟨23739,3080,btE,cvj,bJS,bNi,cz1,cMe⟩
def bJT: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x1c3bc19801000800100080040020010020004002001000df04002001000ec875de0040008013721c7d0020004002004d9680100020010026e70003c80
lemma cMf: c8 bR 954 btF awV bJT= true:= p8ok
def e44: cO bR aP 954 :=
  ⟨23757,4232,btF,awV,bJT,bNj,axe,cMf⟩
def bJU: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x800400200900080240020010008004012009004802688d3f6004d2300120090008024012009004d1a8013c1f004f180012009e0e8006898001e0c800686d3ff004f15f817c49004d29e737460e31802695bc41
lemma cMg: c8 bR 954 btG bsO bJU= true:= p8ok
def e45: cO bR aP 954 :=
  ⟨23978,19584,btG,bsO,bJU,bNk,bMu,cMg⟩
def bJV: List (List Nat):= aE.grid 1 13 81 0x1ffffffffffffffffffff 0x1002000400200900080040020010048010013c5c004801000800100080100120099fa0024008004000802400800400480067be0010048013856009a20000400800400480040120090020024008009e0f002400800400080100080099aa705801000900400138220090024c8f81000400080138800049cad170009c1b004f13a95fc64
lemma cMh: c8 bR 954 btH cvx bJV= true:= p8ok
def e46: cO bR aP 954 :=
  ⟨23979,3200,btH,cvx,bJV,bNl,cze,cMh⟩
def bJW: List (List Nat):= [[7399,5,5,7401,1,7403,1,7404,1,7405,1,5,7400,7407,5,5,5,7406,1,7398,1,7408,1,5,1,1,5,1,1,1,1,1,1,1,5,1,1]]
lemma cMi: c8 bR 954 btI adZ bJW= true:= p8ok
def e47: cO bR aP 954 :=
  ⟨27648,32528,btI,adZ,bJW,bNm,aji,cMi⟩
def bJX: List (List Nat):= [[5,7411,5,7415,1,1,7417,7412,7413,7416,5,7410,1,1,1,5,1]]
lemma cMj: c8 bR 954 btJ bsu bJX= true:= p8ok
def e48: cO bR aP 954 :=
  ⟨27649,16144,btJ,bsu,bJX,bNn,bMb,cMj⟩
def bJY: List (List Nat):= [[7382,7381,7,7383,3,7384,7385],[7338,7337,7,7340,3,7341,7342],[3,3,3,3,1,1,1],[6809,6795,7,9,1,1,1],[7406,7398,5,5,1,1,1],[6665,6651,5,5,3,9,5],[7,7,3,5,3,7,5]]
lemma cMk: c8 bR 954 btK btm bJY= true:= p8ok
def e49: cO bR aP 954 :=
  ⟨27682,20240,btK,btm,bJY,bNo,bN1,cMk⟩
def bJZ: List (List Nat):= [[7349],[7374],[7378],[5650],[6314],[3],[6691],[6835],[7410],[7],[7381]]
lemma cMl: c8 bR 954 btL awR bJZ= true:= p8ok
def e4a: cO bR aP 954 :=
  ⟨27683,3856,btL,awR,bJZ,bNp,axa,cMl⟩
def bK0: List (List Nat):= [[7423],[6911],[5708],[7359],[7420],[7390]]
lemma cMm: c8 bR 954 btM bsk bK0= true:= p8ok
def e4b: cO bR aP 954 :=
  ⟨27717,13072,btM,bsk,bK0,bNq,bM1,cMm⟩
def bK1: List (List Nat):= aE.grid 1 13 36 0xfffffffff 0x1800c00a0030018004006003001e25c007ccf001f32f96dcafd8b6bb35b3802001f3e8007ac6c12800f9fbcbcc6d723b6b3cbdc5e720b041cdf
lemma cMn: c8 bR 954 btN dB3 bK1= true:= p8ok
def e4c: cO bR aP 954 :=
  ⟨27751,784,btN,dB3,bK1,bNr,cZp,cMn⟩
def bK2: List (List Nat):= [[1,1,1,1,1,1,1,1,1,1],[1,3,5,3,5,7,3,7,5,3],[1,5,5,9,5,9,3,9,5,6740],[1,3,9,3,4595,9,3,9,5,3],[1,5,5,7397,1,1,1,9,5,7402],[1,7,9,9,1,1,1,9,5,7075],[1,3,3,3,1,1,1,3,3,3],[1,7,9,9,9,9,3,1,1,1],[1,5,5,5,5,5,3,1,1,1],[1,3,5555,3,5559,5557,3,1,1,1]]
lemma cMo: c8 bR 954 btO btO bK2= true:= p8ok
def e4d: cO bR aP 954 :=
  ⟨27920,27920,btO,btO,bK2,bNs,bNs,cMo⟩
def bK3: List (List Nat):= [[1,1,1,1],[3,3,1,3],[5,9,3,6767],[3,3,3,3],[3,3,3,1],[7,9,3,1],[5,7409,1,7414],[7,9,1,7101],[5,5,3,1],[3,3,3,3]]
lemma cMp: c8 bR 954 btP bs4 bK3= true:= p8ok
def e4e: cO bR aP 954 :=
  ⟨27921,11536,btP,bs4,bK3,bNt,bLK,cMp⟩
def bK4: List (List Nat):= [[9,9,9,9],[5534,5532,5536,9],[7383,7379,7384,9],[7306,7305,7307,9],[5694,3,5696,9],[5719,7,5721,9],[7354,7352,7355,1],[5563,7,5565,5],[1,1,1,1],[7365,7363,7366,5],[7322,7321,7323,9],[5577,5575,5579,9],[5422,5413,5427,9],[5592,3,5594,1],[5,5,5,5],[7340,7336,7341,9],[3,3,1,3],[5,9,9,9],[5,7,7,7],[9,9,9,9],[9,9,9,9],[5,9,9,9],[5,9,9,9],[5,7,7,7],[9,9,9,9],[9,9,1,9],[9,7,9,9],[9,3,9,9],[9,9,1,9],[3,3,1,3],[9,9,9,9],[9,3,9,9],[5,7397,1,9],[9,9,1,9]]
lemma cMq: c8 bR 954 btQ bt0 bK4= true:= p8ok
def e4f: cO bR aP 954 :=
  ⟨27954,19728,btQ,bt0,bK4,bNu,bMG,cMq⟩
def bK5: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x18024006003004801c00e003004801c00e009e69800c00e009e6180279e2009a92802793351c0018024012009e4a571c012003003800f97000900480269b9c89e430026c1dcd1ace7337966005004800400e003
lemma cMr: c8 bR 954 btR cvJ bK5= true:= p8ok
def e4g: cO bR aP 954 :=
  ⟨27955,3344,btR,cvJ,bK5,bNv,czr,cMr⟩
def bK6: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x48014012009002801400a005004801400a005004f2b00120050048016bb1cc5002802400a0090048024012009004d8bb935c96b1500240135c3acf597eb77657e5d002791a009004f22aa7b5d4e638026c85cdb
lemma cMs: c8 bR 954 btS bsD bK6= true:= p8ok
def e4h: cO bR aP 954 :=
  ⟨27962,19472,btS,bsD,bK6,bNw,bMj,cMs⟩
def bK7: List (List Nat):= aE.grid 1 13 81 0x1ffffffffffffffffffff 0x5003802400a005002801400a0090028024006003004801c00e007003800c00e007001801c00e007003801c00e009acd72dc012005002801400a00500380140120090038024012009004802401362c004d45f92e007003801c00e009e460024012009a6bf21f90a009b05734000a005004d74000e007e588016a70007e42736b991644
lemma cMt: c8 bR 954 btT cvl bK7= true:= p8ok
def e4i: cO bR aP 954 :=
  ⟨27963,3088,btT,cvl,bK7,bNx,cz3,cMt⟩
def bK8: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x300180040020010008004002001000e4180020010018004003cdcc3dece4003af5dea73ec002003000ef8000600300180079fc001001800f68a001
lemma cMu: c8 bR 954 btU cxd bK8= true:= p8ok
def e4j: cO bR aP 954 :=
  ⟨27989,8464,btU,cxd,bK8,bNy,cAR,cMu⟩
def bK9: List (List Nat):= aE.grid 1 13 52 0xfffffffffffff 0x800400200900480040020010008024002009004f2b40120090008024012009004802793a009004d76b9375bde635792b96001e4900240136230048026c30001b200004013655e45f2eea9f661004d6af9c5cc0
lemma cMv: c8 bR 954 btV bsY bK9= true:= p8ok
def e4k: cO bR aP 954 :=
  ⟨28082,19712,btV,bsY,bK9,bNz,bME,cMv⟩
def bKa: List (List Nat):= aE.grid 1 13 81 0x1ffffffffffffffffffff 0x1000800c00200900080040020010018004006009001800c012003001d714006003003801c006009e61000c0060010008024006003000800c00600100180240020090048024013c9c0048026a35c98004f24c006009004800c002009004d858006009004d36b910003004d830003ccc0048006b4e003001f2caa92003e70f242cc7cc1
lemma cMw: c8 bR 954 btW cvH bKa= true:= p8ok
def e4l: cO bR aP 954 :=
  ⟨28083,3328,btW,cvH,bKa,bNA,czp,cMw⟩
def bKb: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x100080040020010028004002001000800400a00100080179b2005000f2bb93e0050028007871c210028014003721000db44003c4ab99f400002005
lemma cMx: c8 bR 954 bv8 btb bKb= true:= p8ok
def e4m: cO bR aP 954 :=
  ⟨32290,19968,bv8,btb,bKb,bOH,bMR,cMx⟩
def bKc: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x1e6a00040020010008014002001e1980040020010028004002005b648014003cb4e50801400a001e11801400a001b928004003c50b9bf408002005
lemma cMy: c8 bR 954 adX awK bKc= true:= p8ok
def e4n: cO bR aP 954 :=
  ⟨32291,3584,adX,awK,bKc,ajg,ax3,cMy⟩
def bKd: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x1e1e00065380010008004002005000800400a001000f37400200500080175f6001c8ae16c00a005000801400b6480008014003cbee2d5250002001
lemma cMz: c8 bR 954 bva bsb bKd= true:= p8ok
def e4o: cO bR aP 954 :=
  ⟨32325,12800,bva,bsb,bKd,bOJ,bLS,cMz⟩
def bKe: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x10008004002001000800400200500280040020010028006c60005000d7b0003ca500080168ec0050028006577926002f382e760010008016dbd64f
lemma cMA: c8 bR 954 adY bts bKe= true:= p8ok
def e4p: cO bR aP 954 :=
  ⟨32392,23552,adY,bts,bKe,ajh,bN7,cMA⟩
def bKf: List (List Nat):= aE.grid 1 13 37 0x1fffffffff 0x1000801400200100080040020010008014002001002800787e00196d80070e0005002801784f4830028006e5e001b798006bf6001a55801400b405
lemma cMB: c8 bR 954 adZ btI bKf= true:= p8ok
def e4q: cO bR aP 954 :=
  ⟨32528,27648,adZ,btI,bKf,aji,bNm,cMB⟩
def bKg: List (List Nat):= aE.grid 1 13 189 0x1fffffffffffffffffffffffffffffffffffffffffffffff 0x100080040020050028004002005661000400386bafce194002001000d7a8002c3bc2b801400a005002801400a0090008026bc4009004d7580133fd00080040135c1adcdcb6952009004d29798965d00480240020019f5802693f653b268027973cabb8f800400a005002801400a00500080040037a0000f09a903791000f293243474000e46c002e05bc46446f05c9ee10000400a005002801400a0050028015d1800900480040134680048024013c1c000f256c50009e488026c434480008026879c13004d0cae73c5e00480278abc47b98800400a005002801681f40ca05501ebef5f2aef574ae575afad4dca2f7d63cbdaf29f8537a9a43de6ac71636a3d58cb947c25a3751928bd741e85514fa1173ee8374125dfccae64dd1f887743e3371979c95849e85c72e2970cb825bf2dcf69a
lemma cMC: c8 bR 954 bvb bsz bKg= true:= p8ok
def e4r: cO bR aP 954 :=
  ⟨32698,19456,bvb,bsz,bKg,bOK,bMf,cMC⟩
def bKh: List (List Nat):= aE.grid 1 13 246 P8.ze 0x1972001000801d86400300280140020030008024006009004800c008004000800400e007003801c00e004002001c00e001002000c0060010008020010003001800c002009001800c002005002800c00a005002801000a0010008004002001bce8004008007bc700040100086fe5e140060040025dfc00a005002801400ae8300200240020090020024012004002000400e0070020024006009001801000200800400200100030040020010009004801000a005002800c006003003801c00e003001800c00e004000801c002001001800c008001001800c00600300200200115dc001d73800e003001801c00f5adad2800c006004e585c8c002005bdc800ef600040020012f59ca6e145e90006004003801c0060030025e54008004004002001000800180100080080020010002001e515e2f848004e50708800200400200168d9462a2d0010009c1ab47f42400f44f002723ed0bd0700400200100040047032cedd05001f20ece5d030027132e6bd0100080165cbc42e718010011749ba2d60679b719b88dc26e036f9003db90007697
lemma cMD: c8 bR 954 bvc cvg bKh= true:= p8ok
def e4s: cO bR aP 954 :=
  ⟨32699,3072,bvc,cvg,bKh,bOL,cyZ,cMD⟩
def bKi: List (List Nat):= aE.grid 1 13 532 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x8004002001000800400600100080040020030018004002001000800c002001000800c002003000800c00200100080040060040008004002003000800400200100180040080010008004008001000800c0080030008004002001000800c00600100080040060010018010002001000800c008003000800400600100080040080010008004002001000800c00200100080100020030008004006001000800400200100080040020010008004002001000800400200100080040020030008004002004001800400a0010018004002001002001000800400200040020010018004006003001800400200100080100020010018004002004000801000800100080040020030018004008001000800400200100080040060010008004002003000800400600100080040020010008010002001002800400200100180040060010008010008004000800c0020010008004006001000800400200100080040060030008004002003000800c002003000800c002003002000c002004000800400200300180040060030018004002001002000c0020010008004002003000800c00200100200040020030018004002001001800c002001000800c0020010008004006001000800400600300080040020010008004008004000800c006003000800c0020010008004002001000800c00200100080040080010008014002001000800400200100080040020030018004002001001800c0080030018004006001001800400600300180040080010018004008004002000400200100080100020010008004008001000800c006001000800c006004000800c0060010028004002003001800c0060030018004008001001800400600300180040020030008004006001000800c006003001800c006001002000400600100380040020010018004002003001800c00a003001800400600100180040060030018004008003000800400200400200040060030018004006003000800c002001000800400200100080040020010008004002003001800c002003001800c002001001800c006003000800c006003000800c00600300180040060030018004002001000800c002001000800400357e9e50004006004002801000800400200040060070008010006008000800400200100080040020040008024006003002001000800400080100060040008010002004
lemma cME: c8 bR 954 ae0 dY3 bKi= true:= p8ok
def e4t: cO bR aP 954 :=
  ⟨32767,0,ae0,dY3,bKi,ajj,bx2,cME⟩
end fD
end
section
open dD dM dM.Num
namespace fD
def e6h: Array (cO bR aP 954) := #[eFK,eFL,ezU,ezV,ezW,ezX,ezY,ezZ,eA0,eA1,eA2,eA3,eA4,erU,erV,erW,erX,erY,erZ,es0,es1,es2,es3,es4,es5,es6,es7,es8,es9,esa,esb,esc,ese,esf,esg,esh,esi,esj,esk,esl,esm,eso,esp,esq,esr,esu,esv,esw,esx,esy,esz,esA,esB,esC,esD,esE,esF,ejg,ejh,eji,ejj,ejk,ejl,ejm,ejn,ejo,ejp,ejq,ejr,ejs,ejt,eju,ejv,ejw,ejx,ejy,ejz,ejA,ejB,ejC,ejD,ejE,ejF,ejG,ejH,ejI,ejJ,ejK,ejL,ejM,ejN,ejO,ejP,ejQ,ejR,ejS,ejT,ejU,ejV,ejW,ejX,ejY,ejZ,ek0,ek2,ek3,ek4,ek5,ek6,ek7,ek8,ek9,eka,ekb,ekc,ekd,eke,ekf,ekg,ekh,eki,ekj,ekk,ekl,ekm,ekn,eko,ekp,ekq,ekr,eks,ekt,eku,ekv,ekw,ekx,eky,ekz,ekA,ekB,ekC,ekD,ekE,ekF,ekG,e2s,e2t,e2u,e2v,e2w,e2x,e2y,e2z,e2A,e2B,e2C,e2D,e2E,e2F,e2G,e2H,e2I,e2J,e2K,e2L,e2M,e2N,e2O,e2P,e2Q,e2R,e2S,e2T,e2U,e2V,e2W,e2X,e2Y,e2Z,e31,e32,e33,e34,e35,e36,e37,e38,e39,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e3k,e3l,e3m,e3n,e3o,e3p,e3q,e3r,e3s,e3t,e3u,e3v,e3w,e3x,e3y,e3z,e3A,e3B,e3C,e3D,e3E,e3F,e3G,e3H,e3I,e3J,e3K,e3L,e3M,e3N,e3O,e3P,e3Q,e3R,e3S,e3T,e3U,e3V,e3W,e3X,e3Y,e3Z,e41,e42,e43,e44,e45,e46,e47,e48,e49,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e4k,e4l,e4m,e4n,e4o,e4p,e4q,e4r,e4s,e4t]
lemma cBs: tJ.rows.toList.map (fun l=> (l.u,l.v)) =
    e6h.toList.map (fun r=> (r.u,r.v)):= by rfl
lemma cIU: Coverage tJ fq aP 11 :=
  aw6 ai6 dGa cBs
end fD
end
end
section
section
open MeasureTheory Filter Finset eD bY eW dD
open d5 dM dM.Num Me uW
open F9 (aAF a8A bwX e9o Bv bPR)
namespace dL
lemma zD (d: Guarded) (cuts: C→ C→ Nat)
    (h: d.primary.hall.all (fun g=> decide (Ao d cuts (64*g.key)))= true)
    (t: Fin (tests d.primary).size): Ao d cuts (tests d.primary)[t].2:= by
  have hx:= Array.getElem_mem_toList (xs:= tests d.primary) t.isLt
  change (tests d.primary)[t] ∈ (d.primary.hall.flatMap j5.entries).toArray.toList at hx
  rw [List.toList_toArray] at hx
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hx
  change (tests d.primary)[t] ∈ g.weights.map (fun w=> (w.1,64*g.key+w.2.val)) at hm
  obtain ⟨p,_,hp⟩ := List.mem_map.mp hm
  have ha: Ao d cuts (64*g.key) :=
    of_decide_eq_true (List.all_eq_true.mp h g hg)
  rw [← hp]
  change Ao d cuts (64*g.key+p.2.val)
  have hb:= p.2.isLt
  have h0: (64*g.key+p.2.val) / 768= (64*g.key) / 768:= by omega
  have h1: (64*g.key+p.2.val) / 128= (64*g.key) / 128:= by omega
  have h2: (64*g.key+p.2.val) / (2:Nat)^6= (64*g.key) / (2:Nat)^6:= by
    change (64*g.key+p.2.val) / 64= (64*g.key) / 64
    omega
  simpa only [Ao,qg,oM,qw,
    Nat.testBit_eq_decide_div_mod_eq,h0,h1,h2] using ha
private lemma alC (p: Profile 2) (i j: C) (h: adjacent (e4 p) i j= true) :
    ![i,j] ∈ support p ∨ ![j,i] ∈ support p:= by
  obtain ⟨_,hp⟩ := (Bk p i j).mp h
  exact hp.imp mem_support.mpr mem_support.mpr
private lemma bw3 (d: Guarded) (cuts: C→ C→ Nat)
    (p: Profile 2) (hMask: e4 p= d.root)
    (hO: a3x d.required (support p))
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1 / 6)
    (t: Nat) (hAnc: Ao d cuts t) :
    ∃ q ∈ support p,q ∈ Mt t:= by
  let i:= qg t
  let j:= oM t
  by_cases h: qw t= true
  · have hA: (i,j) ∈ d.required ∨
        (adjacent d.root i j= true∧ i ∈ bkO (cuts i j) ∧
          j ∉ bkO (cuts i j)∧ ac1 d.root (bkO (cuts i j)) i j):= by
      simpa [Ao,ac1,i,j,h] using hAnc
    refine ⟨![i,j], ?_,by simp [Mt,i,j,h]⟩
    rcases hA with hReq | ⟨hEdge,hi,hj,hUnique⟩
    · exact hO _ hReq
    · exact mem_support.mpr ((NG p d.root hMask hu (bkO (cuts i j))
          hi hj hUnique hEdge).1)
  · have hA: adjacent d.root i j= true:= by
      simpa [Ao,i,j,h] using hAnc
    rcases alC p i j (hMask.symm ▸ hA) with h₁ | h₂
    · exact ⟨![i,j],h₁,by simp [Mt,i,j,h]⟩
    · exact ⟨![j,i],h₂,by simp [Mt,i,j,h]⟩
noncomputable def axy (d: Guarded) (q: Words 3): ℝ:= Eh d (q 0) (q 1) (q 2)
private lemma avN (d: Guarded) (q: Words 2) :
    k3.projected (axy d) q =
      ((∑ k: C,Eh d (q 0) (q 1) k: Int): ℝ) / 6:= by
  unfold k3.projected axy
  rw [Int.cast_sum]
  congr 1
private lemma bzI (d: Guarded) (hB: o9 d.primary) (l: Lift)
    (hl: cCO d l) (p: Profile 3)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1 / 6)
    (hw : ∀ q ∈ support p,permits d.root (q 0) (q 1)= true ∧
      fits l.u l.v (q 0) (q 1) (q 2)= true) :
    k3.score (axy d) p ≤
      ((d.primary.budget: ℝ) - ∑ t: Fin (tests d.primary).size,
        ((tests d.primary)[t].1: ℝ) *
          Ew (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) p) / 6:= by
  let g: Fin 3→ C→ ℝ:= fun a i=> awF d l a i
  have hs:= Ec (axy d) p hu g (by
    intro q hq
    rw [Fin.sum_univ_three]
    dsimp only [axy,g]
    exact_mod_cast (hl.2 (q 0) (q 1) (q 2) (hw _ hq).1 (hw _ hq).2))
  have hG: (∑ a: Fin 3, ∑ i: C,g a i) +
      (Ez d.primary l.u l.v: ℝ)≤ (d.primary.budget: ℝ):= by
    have he:= hl.1
    simp only [r6] at he
    dsimp only [g]
    exact_mod_cast he
  let n:= (tests d.primary).size
  have hE :
      (∑ t: Fin n,((tests d.primary)[t].1: ℝ) *
        Ew (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) p) ≤
      (Ez d.primary l.u l.v: ℝ):= by
    rw [Kw,r6,Int.cast_sum]
    apply sum_le_sum
    intro t _
    have ht: 0≤ ((tests d.primary)[t].1: ℝ):= by exact_mod_cast hB.2 t
    by_cases hp: Dw (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) p
    · have htest:= D6.aTt l.u l.v (tests d.primary)[t].2
        (fun q hq=> (hw q hq).2) hp
      have hmem: p ∈ {z | Dw (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) z}:= hp
      have he: Ew (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) p= 1 :=
        Set.indicator_of_mem hmem _
      have hfast: Nj (neighbors l.u) (neighbors l.v) (tests d.primary)[t].2= true :=
        (ayw _ _ _).trans htest
      rw [he,if_pos hfast,mul_one]
    · have hmem: p ∉ {z | Dw (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) z}:= hp
      have he: Ew (Mt (tests d.primary)[t].2) (agQ (tests d.primary)[t].2) p= 0 :=
        Set.indicator_of_notMem hmem _
      rw [he,mul_zero]
      split
      · exact ht
      · simp
  linarith
lemma Cd {ε: ℝ} {μ: Dist}
    (h: Laws ε μ) (d: Guarded) (cuts: C→ C→ Nat)
    (hd: zY d= true) (hB: o9 d.primary)
    (hA : ∀ t: Fin (tests d.primary).size,Ao d cuts (tests d.primary)[t].2)
    (hN : ∀ i j: C,permits d.root i j= true→ 0≤ zO 6 (Eh d i j))
    (i j: C) (hi: adjacent d.root i j= true)
    (hij: 0< zO 6 (Eh d i j)) (hji: 0< zO 6 (Eh d j i))
    (S: Finset (Words 2)) (hM: b9 S 0 1= d.root)
    (hReq: a3x d.required S) :
    c7 μ 2 {p | support p= S}= 0:= by
  by_contra hn
  let E: Set (Profile 2):= {p | support p= S}
  let U: Set (Profile 2):= {p | ∀ a i,mass p (fun q=> decide (q a= i))= 1/6}
  have hU: (c7 μ 2) Uᶜ= 0:= mem_ae_iff.mp (h.uniform 2)
  have hEU: (c7 μ 2) (E ∩ U) ≠ 0:= by
    rw [measure_inter_conull hU]
    exact hn
  obtain ⟨p,hpS,hpu⟩ := nonempty_of_measure_ne_zero hEU
  have hpS' : support p= S:= hpS
  have hpM: e4 p= d.root:= by
    rw [← gC,hpS',hM]
  have hpO: a3x d.required (support p):= hpS'.symm ▸ hReq
  apply hn
  refine QC h S (axy d) d.primary.budget
    (fun t: Fin (tests d.primary).size=> Mt (tests d.primary)[t].2)
    (fun t=> agQ (tests d.primary)[t].2) (fun t=> (tests d.primary)[t].1)
    (fun t=> by exact_mod_cast hB.2 t)
    (fun t=> hpS' ▸ bw3 d cuts p hpM hpO hpu _ (hA t)) ?_ ?_ ?_ ?_
  · intro q hq
    have hqx: permits d.root (q 0) (q 1)= true :=
      hM ▸ D6.Ky hq
    have hh:= hN (q 0) (q 1) hqx
    rw [avN]
    rw [r6] at hh
    exact div_nonneg (by exact_mod_cast hh) (by norm_num)
  · rcases alC p i j (hpM.symm ▸ hi) with hl | hr
    · refine ⟨![i,j],hpS' ▸ hl,?_⟩
      rw [avN]
      apply div_pos _ (by norm_num)
      rw [r6] at hij
      exact_mod_cast hij
    · refine ⟨![j,i],hpS' ▸ hr,?_⟩
      rw [avN]
      apply div_pos _ (by norm_num)
      rw [r6] at hji
      exact_mod_cast hji
  · have hb: 6* (d.primary.budget: ℝ) ≤ ∑ t: Fin (tests d.primary).size,
        ((tests d.primary)[t].1: ℝ)* (Cc (tests d.primary)[t].2: ℝ):= by
      have he:= hB.1
      rw [r6] at he
      exact_mod_cast he
    simp only [aaP] at hb
    rw [← sum_div]
    apply (le_div_iff₀ (by norm_num: (0: ℝ)< 6)).2
    linarith
  · filter_upwards [h.uniform 3,h.triangle] with z hzU hzT hzS
    have hZ: b9 (support z) 0 1= d.root:= by
      rw [D6.parentMask,hzS,hM]
    let v₀:= b9 (support z) 1 2
    let u:= kH d.root v₀
    let v:= kH d.root u
    have hg: awv d.root (support z) u v:= enlarged (tq hzT) hZ
    have hx: iW (support z) S:= by
      intro q
      rw [← hzS]
      exact r9 z q
    have hReq' : djG d u v= true:= bvo d.required hReq hx hg.fitsAll
    obtain ⟨l,hl,hv,hGood⟩ := resolve d hd (closed d hd v₀) (Ka d.root v₀)
      hg.covered hReq'
    exact bzI d hB l hGood z hzU (by rw [hl,hv]; exact hg.fitsAll)
end dL
open MeasureTheory Filter Finset eD bY eW dD
open d5 uW
namespace F9
private lemma cfj (i j: C): jB i j= jB j i:= by
  simp only [jB,min_comm i.val j.val,max_comm i.val j.val]
private lemma bvy (p: Profile 2)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6) :
    D7.EZ (fun q=> (p q: ℝ)) (1/6):= by
  intro a i
  rw [← Finset.sum_filter]
  simpa only [mass,decide_eq_true_eq] using hu a i
private lemma aMD {S: Finset (Words 2)} {i j: C} :
    BZ S 0 1 i j ↔ ![i,j] ∈ S:= by
  constructor
  · rintro ⟨q,hq,ha,hb⟩
    have h1: q = ![i,j]:= (finTwoArrowEquiv C).injective (Prod.ext ha hb)
    rwa [h1] at hq
  · intro h
    exact ⟨_,h,rfl,rfl⟩
lemma aoV {m: Nat} (p: Profile 2) (hm: e4 p= m)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (M: List (Nat × Nat)) (hM: bwX m M= true)
    (e: Fin 15) (he: m.testBit e.val= true) :
    ∃ a ∈ M,a.1.testBit e.val= true ∧
      Bv a.2 (fun i j => ![i,j] ∈ support p):= by
  let i:= (jf.edge e).1
  let j:= (jf.edge e).2
  obtain ⟨hij,hE⟩ := jf.Bn e
  have hEdge: adjacent (e4 p) i j= true:= by
    have hx: i ≠ j:= hij.ne
    simpa [adjacent,hx,hm,hE,i,j] using he
  have orient (a b: C) (hab: a ≠ b) (hb: jB a b= e.val)
      (hp: 0< (p ![a,b]: ℝ)) : ∃ a ∈ M,a.1.testBit e.val= true ∧
        Bv a.2 (fun i j => ![i,j] ∈ support p):= by
    obtain ⟨f,hfix,hS⟩ := D7.Fy
      (by norm_num: (0:ℝ)< 1/6) (fun q=> (p q).2.1) (bvy p hu)
      (A:= fun q=> q ∈ support p) (fun _ h=> mem_support.mpr h)
      0 1 (q := ![a,b]) hp
    have hf: f a= b:= hfix
    have hS' (c: C) : ![c,f c] ∈ support p:= aMD.mp (hS c)
    have hSub: kT (a8A f) m:= by
      apply (l7 _ _).mpr
      intro r hr
      obtain ⟨c,hc,hcr⟩ := List.mem_map.mp ((Gk _ _).mp hr)
      have hne: c ≠ f c:= bne_iff_ne.mp (List.mem_filter.mp hc).2
      have ha: adjacent (e4 p) c (f c)= true :=
        (Bk p c (f c)).mpr ⟨hne,Or.inl (mem_support.mp (hS' c))⟩
      simpa [adjacent,hne,hm,hcr] using ha
    have hFits: Bv (aAF f) (fun i j => ![i,j] ∈ support p) :=
      bPR hS'
    refine ⟨(a8A f,aAF f),e9o hM (fun i j h=> f.injective h) hSub,?_ ,hFits⟩
    apply (Gk _ _).mpr
    apply List.mem_map.mpr
    refine ⟨a,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr (by rwa [hf])⟩,?_⟩
    rw [hf,hb]
  obtain ⟨_,ha | hb⟩ := (Bk p i j).mp hEdge
  · exact orient i j hij.ne hE ha
  · exact orient j i hij.ne.symm ((cfj j i).trans hE) hb
def Kh (S: Finset (Words 2)): Finset (Words 2) :=
  univ.filter fun q => ![q 1,q 0] ∈ S
lemma avP (S: Finset (Words 2)) (i j: C) :
    ![i,j] ∈ Kh S ↔ ![j,i] ∈ S:= by
  simp [Kh]
lemma dPk (S: Finset (Words 2)) :
    b9 (Kh S) 0 1= b9 S 0 1:= by
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [gP,gP,aMD,aMD,
    aMD,aMD,avP,avP,or_comm]
private lemma eAk (q: Words 2) :
    q ∘ (Z6 (0: Fin 2) 1).symm = ![q 1,q 0]:= by
  apply (finTwoArrowEquiv C).injective
  apply Prod.ext
  · have h: (Z6 (0: Fin 2) 1).symm 0= 1:= by decide
    exact congrArg q h
  · have h: (Z6 (0: Fin 2) 1).symm 1= 0:= by decide
    exact congrArg q h
lemma dh9 {ε: ℝ} {μ: Dist} (h: Laws ε μ) (S: Finset (Words 2))
    (hS: c7 μ 2 {p | support p= S} ≠ 0) :
    c7 μ 2 {p | support p= Kh S} ≠ 0:= by
  let σ: Z5 (Fin 2):= Z6 0 1
  let R: Profile 2→ Profile 2:= fun p q=> p (q ∘ σ.symm)
  have hR: Measurable R:= Measurable.of_eval (fun q=> measurable_pi_apply (q ∘ σ.symm))
  have hEq (p: Profile 2): support (R p)= Kh (support p):= by
    ext q
    have rh: q ∘ σ.symm = ![q 1,q 0]:= eAk q
    simp [Kh,mem_support,R,rh]
  let A: Set (Profile 2):= {p | support p= S}
  let B: Set (Profile 2):= {p | support p= Kh S}
  have hB: MeasurableSet B:= vN (Kh S)
  have hsub: A ⊆ R ⁻¹' B:= by
    intro p hp
    have hp' : support p= S:= hp
    change support (R p)= Kh S
    rw [hEq,hp']
  intro hn
  have hMap: (c7 μ 2).map R= c7 μ 2:= h.permute 2 σ
  have hzero: (c7 μ 2) (R ⁻¹' B)= 0:= by
    rw [← Measure.map_apply hR hB,hMap]
    exact hn
  exact hS (measure_mono_null hsub hzero)
lemma BL {ε: ℝ} {μ: Dist} (h: Laws ε μ)
    {S: Finset (Words 2)} {req: List (C × C)} {flip: Bool} {m: Nat}
    (hm: b9 S 0 1= m) (hS: c7 μ 2 {p | support p= S} ≠ 0)
    (hfit: Bv (pattern req flip) (fun i j => ![i,j] ∈ S))
    (hNull : ∀ T: Finset (Words 2),b9 T 0 1= m→ a3x req T →
      c7 μ 2 {p | support p= T}= 0): False:= by
  cases b: flip
  · have hOr: a3x req S:= by
      intro ij hi
      have hp: (if flip then ![ij.2,ij.1] ∈ S else ![ij.1,ij.2] ∈ S):= cVZ hfit hi
      simpa [b] using hp
    exact hS (hNull S hm hOr)
  · have hOr: a3x req (Kh S):= by
      intro ij hi
      rw [avP]
      have hp: (if flip then ![ij.2,ij.1] ∈ S else ![ij.1,ij.2] ∈ S):= cVZ hfit hi
      simpa [b] using hp
    exact (dh9 h S hS)
      (hNull (Kh S) ((dPk S).trans hm) hOr)
end F9
end
end
section
open Finset bY dD jG
namespace bF.Recursive
abbrev tZ: Finset Col:= {0,1,2}
def DY (J: Finset Col) (a b: Col): Bool :=
  decide (a ∈ J) == decide (b ∈ J)
lemma Dq (e: Z5 Col) (J K: Finset Col) :
    (K= J.map e.toEmbedding∨ K= Finset.univ \ J.map e.toEmbedding) ↔
      ∀ a b,DY K (e a) (e b)= DY J a b:= by
  constructor
  · rintro (rfl | rfl) a b
    · simp [DY]
    · by_cases ha: a ∈ J <;> by_cases hb: b ∈ J <;>
        simp [DY,ZA,ha,hb]
  · intro related
    by_cases matching: (e 0 ∈ K)↔ (0 ∈ J)
    · left
      ext x
      obtain ⟨a,rfl⟩ := e.surjective x
      have same:= related 0 a
      simp only [Z9,Z7]
      by_cases h0: (0: Col) ∈ J <;> by_cases ha: a ∈ J <;>
        by_cases kae: e a ∈ K <;> simp_all [DY]
    · right
      ext x
      obtain ⟨a,rfl⟩ := e.surjective x
      have same:= related 0 a
      simp only [ZA,Finset.mem_univ,Z9,
        Z7,true_and]
      by_cases h0: (0: Col) ∈ J <;> by_cases ha: a ∈ J <;>
        by_cases kae: e a ∈ K <;> simp_all [DY]
private lemma Mc {m n k: Nat} {e f: Z5 Col}
    (a: Renames m n e) (b: Renames n k f): Renames m k (e.trans f) :=
  ⟨fun _ _ h=> (e.trans f).injective h,(e.trans f).surjective,
    fun i j=> (a.2.2 i j).trans (b.2.2 (e i) (e j))⟩
private lemma alA {m n: Nat} {e: Z5 Col}
    (a: Renames m n e): Renames n m e.symm:= by
  refine ⟨fun _ _ h=> e.symm.injective h,e.symm.surjective,fun i j => ?_⟩
  simpa only [Z8] using (a.2.2 (e.symm i) (e.symm j)).symm
lemma bEh {a b c: Key} {e f: Z5 Col}
    (ab: Aligned e a b) (bc: Aligned f b c): Aligned (e.trans f) a c:= by
  refine ⟨Mc ab.1 bc.1, ?_,bc.2.2.1.trans ab.2.2.1, ?_⟩
  · apply (Dq _ _ _).mpr
    intro i j
    exact ((Dq _ _ _).mp bc.2.1 (e i) (e j)).trans
      ((Dq _ _ _).mp ab.2.1 i j)
  · rcases ab.2.2.2 with ⟨al,ar⟩ | ⟨al,ar⟩ <;>
      rcases bc.2.2.2 with ⟨bl,br⟩ | ⟨bl,br⟩
    · exact Or.inl ⟨Mc al bl,Mc ar br⟩
    · exact Or.inr ⟨Mc al bl,Mc ar br⟩
    · exact Or.inr ⟨Mc al br,Mc ar bl⟩
    · exact Or.inl ⟨Mc al br,Mc ar bl⟩
lemma dT6 {a b: Key} {e: Z5 Col} (ab: Aligned e a b) :
    Aligned e.symm b a:= by
  refine ⟨alA ab.1, ?_,ab.2.2.1.symm, ?_⟩
  · apply (Dq _ _ _).mpr
    intro i j
    have same:= (Dq _ _ _).mp ab.2.1 (e.symm i) (e.symm j)
    simpa only [Z8] using same.symm
  · rcases ab.2.2.2 with ⟨left,right⟩ | ⟨left,right⟩
    · exact Or.inl ⟨alA left,alA right⟩
    · exact Or.inr ⟨alA right,alA left⟩
open iF bF.j9
lemma aYd {m p u v U V: Nat} (good: Ku m p= true) {sw: Bool}
    (moved: Yh (u,v) p sw= (U,V)) :
    Aligned (oN good) ⟨⟨m,tZ,false⟩,u,v⟩ ⟨⟨m,tZ,false⟩,U,V⟩ := by
  let e:= oN good
  have rename (n: Nat): Renames n (q7 n p) e :=
    ⟨fun _ _ h=> e.injective h,e.surjective,fun i j=> (b9G good n i j).symm⟩
  refine ⟨?_,(Dq e _ _).mpr (dtV good),rfl, ?_⟩
  · simpa only [ali good] using rename m
  cases sw
  · have left: q7 u p= U:= congrArg Prod.fst moved
    have right: q7 v p= V:= congrArg Prod.snd moved
    exact Or.inl ⟨left ▸ rename u,right ▸ rename v⟩
  · have left: q7 u p= V:= congrArg Prod.snd moved
    have right: q7 v p= U:= congrArg Prod.fst moved
    exact Or.inr ⟨left ▸ rename u,right ▸ rename v⟩
end bF.Recursive
end
section
def P8.y3d : Nat := 0x7801f001d007a007201e401c40b8807082e101c10b8207030e051c0938107010e011c0138017001e001b0076006a01d401a0074006601cc019183221e442c8839103212e424c84390832036405c809900f2016401c8018a83141e282c5038a03114e228c44388831056209c411880f1016201c401860b0c06142c281840b08060c2c181829b05260a2c141821b042e084c107820b040e080c0d581a30316060c09581270246043c08581070206038c06980c3016602ac05380a30136025c049808b010e020c0318053008600cc01580270046006c00b8013001e002c0038002e00dc00b4036802c305843b0856106c205825b0496086c105806b00b6012c01d802b0036002b00d600a80350029905303a6054c069805231a46148869105212a4234842901d202a40348028c15180a28545028935124a24544828835105a209440e8815101a201430a8605082a10141ca8385062a0c1414a828d050a087410a820d040a07140d28195031a06140b28145026a04b40928115021a041406280a5012a02340428065008a00d40168025003a00540068004e019c0134126804c84990131426244c42988130926104c10981130126014c0198012b02542ca8495032a02524ca48948329025064a09941128165024a01940126124c049249241241248048c69189230a46048a49141221a442c8849107220a440c88090d921a2432486090b1214a428484c9095212642448469089210e4214841908120b2414c828904b2092410c8209031204a408480c901520264044806900b2012401c802900320023a047058e091c0638046518ca1190632046148c231842302c6048c0318022c245808a8d15122a145408a49148228345058a09140e28145018a0112922504484890111d2238446488c1116222a445288a311422254448888d1112221c4428883110221a44318861109621244218841106220a4412882310422054408880d1016202440388051006200439087110e061c0434a86910d0a1a0432c86510c92190431886230c42186430a86130c22182c30486070c0a180c30085a50b4216142c085690ac215242a085310a52149429185210a26144428585090a0e141428185010992131426184c1094a128c250849509261244246848b0912121c2428483090211a4231846108b2114c228844d089611242238445088611042198431085210942118421083210542098411081e10342058409080e10142018401070a0e041a4834106420c44184830506060c0414c829505220a3414482850502096412a8251049a092412282410462088c1108219042a084c108820d041608241038205040608040d481a5034206340c48185030205a40b28161029a05240a28141026204a409281230242044c088810d0216042408381050206040407480e501c2036406a80d1019a032c06480c7018a030c06080b5016202a405280a30142026404a80930122023c046808b0112021c0428083010201e4038806900ca018c030805900aa014c028804f009a012c0248047008a010c0208039006a00cc0188029004a008c0108019002a004c008800f001a002c0048007000a000c000
end
end
end
