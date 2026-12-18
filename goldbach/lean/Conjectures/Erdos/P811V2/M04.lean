import Conjectures.Erdos.P811V2.M01
import Conjectures.Erdos.P811V2.M03
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace a5B
def bit (n: Nat): Nat:= 1 <<< n
def colors: List Nat:= List.range 6
def pairs (n: Nat): List (Nat × Nat) :=
  (List.range n).flatMap fun a=> ((List.range n).filter (a < ·)).map fun b=> (a,b)
def edge (x y: Nat): Nat :=
  let a:= min x y
  let b:= max x y
  Nat.div (a* (11 - a)) 2+ (b - a - 1)
def dVb (x y: Nat): Nat:= if x == y then 0 else bit (edge x y)
def vertices (e: Nat × Nat): Nat:= bit e.1 ||| bit e.2
def vT (q: List Nat) (a: Nat): Nat:= q[a]?.getD 0
def join (xs: List Nat): Nat:= xs.foldl (· ||| ·) 0
abbrev Renaming:= List Nat × Bool
def adjacent (m a b: Nat): Bool:= (a == b) || m.testBit (edge a b)
def aAx (p: List Nat) (m: Nat): Nat :=
  join ((pairs 6).zipIdx.filterMap fun ((a,b),i) =>
    if m.testBit i then some (dVb (vT p a) (vT p b)) else none)
def cXr (x: Nat): List Nat→ List (List Nat)
  | []=> [[x]]
  | a :: rest=> (x :: a :: rest) :: (cXr x rest).map (a :: ·)
def permutations: List Nat→ List (List Nat)
  | []=> [[]]
  | a :: rest=> (permutations rest).flatMap (cXr a)
def renamings (m: Nat): List Renaming :=
  (permutations colors).flatMap fun p =>
    if aAx p m == m then [(p,false),(p,true)] else []
def cxv (m: Nat): List Nat :=
  let edges:= (pairs 6).map vertices
  let present:= (edges.zipIdx.filter fun (_,i)=> m.testBit i).map Prod.fst
  edges.map fun a =>
    join (edges.zipIdx.filterMap fun (b,j) =>
      if (a &&& b) == 0 && (present.any fun c=> (c &&& (a ||| b)) == 0)
        then none else some (bit j))
def kH (rows: List Nat) (g: Nat): Nat :=
  (rows.zipIdx.foldl (fun acc (a,i)=> if g.testBit i then acc &&& a else acc) 32767)
def types (m: Nat): List (Nat × Nat) :=
  let rows:= cxv m
  let us:= rows.foldl (fun prior r=> (prior ++ prior.map (· &&& r)).eraseDups) [32767]
  let es:= ((pairs 6).zipIdx.filter fun (_,i)=> m.testBit i).map Prod.fst
  (us.mergeSort (· ≤ ·)).filterMap fun u =>
    let v:= kH rows u
    if es.all (fun (a,b)=> colors.any fun k =>
      (adjacent u a k && adjacent v b k) || (adjacent u b k && adjacent v a k))
      then some (u,v) else none
def WX (a b: Nat): Nat:= 6* a+ b
def QE (a: Nat): Nat × Nat:= (a / 6,Nat.mod a 6)
def aV0 (g: Renaming) (x: Nat): Nat :=
  let (a,b):= QE x
  let u:= vT g.1 a
  let v:= vT g.1 b
  if g.2 then WX v u else WX u v
def triple (base k: Nat): Nat:= 6* base+ k
def axh (g: Renaming) (x: Nat): Nat :=
  triple (aV0 g (x / 6)) (vT g.1 (Nat.mod x 6))
def aeA (g: Renaming) (x: Nat): Nat :=
  let a:= x / 6
  let i:= Nat.mod x 6
  6* (if g.2 && a != 2 then 1 - a else a)+ vT g.1 i
def dE2 (g: Renaming) (x: Nat × Nat): Nat × Nat :=
  let u:= aAx g.1 x.1
  let v:= aAx g.1 x.2
  if g.2 then (v,u) else (u,v)
structure Classes where
  rep: Array Nat
  size: Array Nat
  index: Array Nat
def classes (bound: Nat) (items: List Nat) (group: List Renaming)
    (act: Renaming→ Nat→ Nat): Classes:= Id.run do
  let mut rep := #[]
  let mut size := #[]
  let mut index:= Array.replicate bound bound
  for x in items do
    if index[x]! == bound then
      let image:= (group.map (act · x)).eraseDups
      for y in image do
        index:= index.set! y rep.size
      rep:= rep.push x
      size:= size.push image.length
  return ⟨rep,size,index⟩
def ord (x y: Nat × Nat): Bool :=
  x.1< y.1 || (x.1 == y.1 && x.2 <= y.2)
def bEg (pairs: List (Nat × Nat)) (group: List Renaming): List (Nat × Nat):= Id.run do
  let mut reps:= []
  let mut seen:= []
  for t in pairs do
    if !seen.contains t then
      reps:= t :: reps
      seen:= (group.map (dE2 · t)).eraseDups ++ seen
  return reps.reverse
def cyE (bits: Nat): Nat × Nat :=
  let a:= bits &&& 127
  let rest:= bits >>> 8
  if bits.testBit 7 then
    let b:= rest &&& 127
    (a+ 128* b,rest >>> 8)
  else (a,rest)
def decode (rows stored tape: Nat): Array Int:= Id.run do
  let mut result:= Array.replicate rows (0: Int)
  let mut row:= 0
  let mut rest:= tape
  for _ in List.range stored do
    let (delta,afterDelta):= cyE rest
    let (coefficient,afterCoefficient):= cyE afterDelta
    row:= row+ delta
    let value: Int:= if coefficient.testBit 0 then -Int.ofNat (coefficient / 2+ 1)
      else Int.ofNat (coefficient / 2)
    result:= result.set! (row - 1) value
    rest:= afterCoefficient
  return result
def e4D (xs: List Int): Int:= xs.foldl (· + ·) 0
def ciU (pairTypes: Nat→ List (Nat × Nat))
    (m rows scale stored tape: Nat): Bool:= Id.run do
  let y:= decode rows stored tape
  let group:= renamings m
  let baseCells:= (List.range 36).filter fun w =>
    let (a,b):= QE w
    adjacent m a b
  let triples:= baseCells.flatMap fun w=> colors.map (triple w ·)
  let base:= classes 36 baseCells group aV0
  let tri:= classes 216 triples group axh
  let edgePairs:= (pairs 6).filter fun (a,b)=> adjacent m a b
  let conditions:= ((edgePairs.map fun (a,b) =>
    let i:= base.index[WX a b]!
    let j:= base.index[WX b a]!
    (min i j,max i j)).eraseDups).mergeSort ord
  let global:= 1+ conditions.length
  let mut offset:= global+ tri.rep.size
  if 6* y[0]! < 0 then return false
  for (_,k) in conditions.zipIdx do
    if -y[1+ k]! > 0 then return false
  if -e4D ((List.range conditions.length).map (fun k=> y[1+ k]!))> 0 then return false
  for i in List.range base.rep.size do
    let count: Int:= Int.ofNat base.size[i]!
    let requirement:= e4D (conditions.zipIdx.map fun ((a,b),r) =>
      ((if a == i then 6 else 0)+ (if b == i then 6 else 0))* y[r+ 1]!)
    let aggregate:= e4D ((List.range tri.rep.size).map fun r =>
      let w:= tri.rep[r]! / 6
      if base.index[w]! == i then Int.ofNat tri.size[r]! * y[global+ r]! else 0)
    let (a,b):= QE base.rep[i]!
    let target: Int:= if a == b then -6* count* Int.ofNat scale else 0
    if 6* count* y[0]! + requirement - aggregate> target then return false
  for t in bEg (pairTypes m) group do
    let stabilizer:= group.filter fun g=> dE2 g t == t
    let position:= classes 18 (List.range 18) stabilizer aeA
    let support:= triples.filter fun x =>
      let (a,b):= QE (x / 6)
      let k:= Nat.mod x 6
      adjacent t.1 a k && adjacent t.2 b k
    let localCells:= (classes 216 support stabilizer axh).rep
    let budget:= e4D ((List.range position.rep.size).map fun i =>
      Int.ofNat position.size[i]! * y[offset+ i]!)
    if budget< 0 then return false
    for x in localCells do
      let (a,b):= QE (x / 6)
      let k:= Nat.mod x 6
      let mass:= y[offset+ position.index[a]!]! + y[offset+ position.index[6+ b]!]! +
        y[offset+ position.index[12+ k]!]! + y[global+ tri.index[x]!]!
      if mass> 0 then return false
    offset:= offset+ position.rep.size
  return offset == rows
def eFS: Nat→ Nat→ Nat→ Nat→ Nat→ Bool:= ciU types
end a5B
namespace D4
open a5B
def Mv (state: Nat × List Nat) (row: Nat): Nat × List Nat :=
  state.2.foldl (fun (seen,masks) mask =>
    let u:= mask &&& row
    if seen.testBit u then (seen,masks)
    else (seen ||| (1 <<< u),u :: masks)) state
def dw5 (x: Nat): List Nat→ List Nat
  | []=> [x]
  | y :: ys=> if x≤ y then x :: y :: ys else y :: dw5 x ys
def ordered (masks: List Nat): List Nat :=
  masks.foldl (fun xs x=> dw5 x xs) []
def closure (rows: List Nat): List Nat :=
  (rows.foldl Mv (1 <<< 32767,[32767])).2
def types (m: Nat): List (Nat × Nat) :=
  let rows:= cxv m
  let masks:= closure rows
  let es:= ((pairs 6).zipIdx.filter fun (_,i)=> m.testBit i).map Prod.fst
  (ordered masks).filterMap fun u =>
    let v:= kH rows u
    if es.all (fun (a,b)=> colors.any fun k =>
      (adjacent u a k && adjacent v b k) || (adjacent u b k && adjacent v a k))
      then some (u,v) else none
end D4
namespace A8
open a5B
def root: Nat:= 4060
def dual: Array Int :=
  decode 52 18 0x17010b0218030c0117010601050105080b010c010b060b010c040b020c010b090c020b03
def aCG: List Nat :=
  (List.range 36).flatMap fun w =>
    let (a,b):= QE w
    if adjacent root a b then colors.map (triple w ·) else []
def group: List Renaming :=
  let left:= permutations [0,1,2]
  let right:= permutations [3,4,5]
  left.flatMap fun a=> right.flatMap fun b =>
    [(a ++ b,false),(a ++ b,true),(b ++ a,false),(b ++ a,true)]
def bPQ: Classes:= classes 216 aCG group axh
def eJN (w: Nat): Nat:= WX (w / 6) (Nat.mod w 6)
def ckC: Nat :=
  let b:= classes 36 ((List.range 36).filter fun w =>
    adjacent root (QE w).1 (QE w).2) group aV0
  let edgeRows:= ((pairs 6).filter fun (i,j)=> adjacent root i j).map fun (i,j) =>
    let x:= b.index[WX i j]!
    let y:= b.index[WX j i]!
    (min x y,max x y)
  1+ edgeRows.eraseDups.length
def cfD (i: Int): Nat:= 2* i.natAbs+ (if i< 0 then 1 else 0)
def pack (xs: List Int): Nat :=
  xs.foldr (fun i acc=> cfD i ||| (acc <<< 5)) 0
def global: Nat :=
  let tc:= bPQ
  let y:= dual
  let offset:= ckC
  pack ((List.range 216).map fun q =>
    let i:= tc.index[q]!
    if i< tc.rep.size then y[offset+ i]! else 0)
def dSQ: List Nat:= D4.ordered (D4.closure (cxv root))
def supported (t: Nat × Nat) (q: Nat): Bool :=
  let (a,b):= QE (q / 6)
  let c:= Nat.mod q 6
  adjacent t.1 a c && adjacent t.2 b c
def e6o (t: Nat × Nat): Nat × Nat :=
  if (t.1 &&& root) == 0 || (t.2 &&& root) == 0 then (0,0)
  else
    let qs:= aCG.filter fun q =>
      let (a,b):= QE (q / 6)
      a != b && supported t q
    let candidates:= (colors.map fun c=> (c,c)) ++
      (pairs 6).filter fun (a,b)=> adjacent root a b
    (candidates.find? (fun (a,b)=> qs.all fun q =>
      let (x,y):= QE (q / 6)
      let z:= Nat.mod q 6
      x == a || x == b || y == a || y == b || z == a || z == b)).getD (0,0)
private def inverse (g: Renaming): Renaming :=
  (colors.map (fun i=> g.1.idxOf i),g.2)
private def ayN (g: Renaming): List Nat :=
  (pairs 6).map fun (a,b)=> dVb (vT g.1 a) (vT g.1 b)
private def moved (action: List Nat) (m: Nat): Nat :=
  action.zipIdx.foldl (fun acc (e,i)=> if m.testBit i then acc ||| e else acc) 0
private def dFy (flipped: Bool) (action: List Nat) (t: Nat × Nat): Nat × Nat :=
  let u:= moved action t.1
  let v:= moved action t.2
  if flipped then (v,u) else (u,v)
private def representatives (types: List (Nat × Nat)) (gs: List (Renaming × List Nat)) :
    List (Nat × Nat):= Id.run do
  let mut seen: Nat:= 0
  let mut result:= []
  for t in types do
    if !seen.testBit t.1 then
      result:= t :: result
      for (g,action) in gs do
        seen:= seen ||| (1 <<< (dFy g.2 action t).1)
  return result.reverse
def dXk: List (Nat × Nat × Nat × Nat):= Id.run do
  let gs:= group.map (fun g=> (g,ayN g))
  let y:= dual
  let ts:= D4.types root
  let mut result:= []
  let mut offset:= ckC+ bPQ.rep.size
  for t in representatives ts gs do
    let actions:= gs.map fun (g,a)=> (dFy g.2 a t,g)
    let stabilizer:= (actions.filter fun p=> p.1 == t).map Prod.snd
    let pos:= classes 18 (List.range 18) stabilizer aeA
    let norm:= (List.range 18).map fun j => -y[offset+ pos.index[j]!]!
    let mut seen: Nat:= 0
    for (z,g) in actions do
      if !seen.testBit z.1 then
        seen:= seen ||| (1 <<< z.1)
        let g:= inverse g
        let potential:= pack ((List.range 18).map fun j=> norm[aeA g j]!)
        let (a,b):= e6o z
        result:= (z.1,potential,a,b) :: result
    offset:= offset+ pos.rep.size
  return result
lemma eAh: 32767 ∈ dSQ:= by decide +kernel
end A8
end
section
namespace aF
private def dict: Nat:= 0x8000200007fffdf1ffff80002000080fffffff9fffaffef00000100010000000000000000010201e0000800020000801d9a000080002000000207668000200000000000000010000010000000000000704207a681e9a07a0006000080002000000000050505040004010400000000000105050000000001010100050505040100000000000040000000004000000000200008000200007e0000800020000800037600dd8037600d16a205a8816a205a280a4a0292800020ffe00008000200006f4b6f4b6f4b6f4b01000100000000000000000001000000200007fffdffff8008000600008000206000080002000080020000000000000000000008000000039fbce80002000080147914791479147909f509f509f509f501760176017601760018000200008000000200008000600002420013021200070b2202c880b2202c000000000020000000008000000000000a4a029280a4a0290001ffff8000200000080001ffff80000000000000000040000000000000020000800000008200000000000002000200008000800082008200800000000000000000010000000000000000000000000ce722e722e722e722002000080001ffff81818181002181a100000000080000008000000008880000000000000800080080008000088808880800020001800020000000000000001002000080002000080000000000000020008000200008000200e300e300e300e305470547054704d4000000000000000a0000000000000080fff80002000080000000000000000003ffe7fff9fffe7fffff9fffe7fff9fffe08000200007fffe00000000002000000200008000200007f200007fffe00008000000000000001000100000000000000018101810000000080008000008000800181018100810081000000000001000000800080000000000000810000008121000081090000812b008100810000000002828282000000000000000000820082000000000000828202828282008282820000000000000004000000000000000f00000000000000028000200008000200fffe00008000200000008181000081a100008189000081ab0000000000008000008000800080008000810081008100818100000000218121000981090003812b00818181002181a1800000000080808000000000000100010002000180002000000000000000000900098189000381ab80008000000000000000000000810081000000000000000500000000008000000547054705470547800000000000000000000000008000800000000000000001000000000000000b000000000000000600020000800020000800020000800020200008000200008000080002000080000020000800020000000000000000000700000000000000080000000000000000
def bits: Nat→ Nat→ Nat
  | 0,_=> 0
  | n+1,p =>
    let i:= p &&& 127
    if i= 0 then
      ((p >>> 7) &&& 0xffffffffffffffff) ||| (bits n (p >>> 71) <<< 64)
    else
      aV.field 64 dict (i-1) ||| (bits n (p >>> 7) <<< 64)
private def known: Nat := 0x7821f041e00fc017801f001d087a107403e805d007a007221e441c80f9017201e401c48b881f101e201c28b841f081e101c18b821f041e081c0cb818f02ae053c09b812f023e045c0478087009e011c0178027001e001b1076206c05d809b0076006a81d501a8275046a01d401a3b347568e6d19da33346068aed155a28b4446881d0dda19b422682ad045a0874066809d0079cb3394e728ce4b9c373866700cda59b4736866c3cd279a4b3406653cc839903316e621cc4198433046605cc09980f3016542ca8194b7294e528ca4394832866505ca05940728064d3c9a1930726064a4c941924f2496484c90792072406460c8a3912b2246445c889910f21a6430c8539097211e422c829904f2096411c8219037206640ac81390232036382c7018cb718662d3c5a18b0716062a0c5138a231436284c50789a31306248c48789071206238c4538897111e222c4318837106620ac40d88171026186c309860b0c0614ac291850b0a0612dc2458487086610ac20d840f07760e2c1a7834306660c3c16982c305560a3c12982270446085c0f181c30336063c0b18127022e044c07180d30196031c05d80b7015e027c0318053009dc41b8817016e025c01b8016d2ada4db48b6876c2ed855b00b5696ac6d585aa5b52b6a52d405a4bb4836902d1ada21b4416842d045a05b409680ed01594bb2816492c90590bb2156422c825903b2036402c6158c0b16b62c6c5858a1b1416242c42d882b1036202c305852b0a16126c22d844b08760c6c165828b04b608ec115814b0256046c08580cb017602ac04d808b00d5c06b805611ac215806b005574aae5559aaab5554aa8954daa995522aa215406a3b5466a8a95112a20d432a8455086a08d405a8074e0a9c0534ba6914c82988d310a60d4c1295ad2a1a5294a169425282a5034a029385260a4a149269245243a483490291c5228a44b488e9115218a425482e904d208a40d48169025186a309460a8c05176a2c545428a45144a28744ca8965128a24d448e88a5111a2214432885d105a1a5434286150c0a163429685150a1a129424a8435085a109420e83c5072a0d1419a831d058a0a94146825d049a09141168225038a06d40d6819d02ca05540a6813d018a019402e720ce409c0b3812700ce009a893416680cd0099893216640cc8098c93152628cc4c9893311a622cc4498873096610cc2098233042604cc089807300a600cc0097092e025a5cb4196172c2a5824b0196012b0255acab195612a265444a86950b2a0a5344a6094b12942524ca459489290e5144a259443288250c4a15942328425064a069407280a4c349829301252e4a1c941925924a249249209219242e48549069207240a47748e691a5234246648c5916b22c645848aa914b224a444c888910721e2438486e90cd2196429484d9097211e41c4835906320c2414c8239045206240ac8128f091e023a0472d8e531ca2388c7108e0d1c1638146d38d831a4e34946848d031a0233846608cb1194632446458c89190e31846258c43188230c46148c1b182630446068c07180a2c345848b0515da2b345548a9515222a2c5328a5b14a629445258a231442285450389a71312261c4c1896912c225244a08929124e2494486890b120e241447888ed11a2233446588b11156229c44c88951126223c438886310b6214c4288847108a206c40a87850f021d243a087290e4a1c6438a870d0e161c1c36886b10d421a3434486710c9a1914314861d0c1e17842d885910b1a16242b885510a9a151429685190a2a143c27884e909ca138c26c84d509a6132426284c3096a12cc2548499091a122c244847908e6119422a844d088e111421c8435081e0e341c4838507020d341a28329064a0c8418c831506160c1c16882b1053209c412a82470462087410781e1036206a40c5817102ca051c096810f01f203d407180d30196031c05c80b30136023c03c807500e6019c02b804f0071ec33d857b08f60dec13d077a00f21de403c7878e2f1a5e2cbc587882f101e1cbc387842f081e083c08780af011e01bc027502ea01d04ba087402e801cc3b9807250e481c8439047206e405c8038c27180e281c4938907112e221c3cb8507062e0b1c11b8227030e049c08b8107018e029b80b7006c22d841b00b6006b0ed611aa135406a40d445a88350a6a10d2c1a503490690ad211a41b4816900d1e5a30b4586892d121a2134416880d0d1a14b4246846d089a0a34126814d025a043407680ad0119dc33b26754ce699cc33886674cc41980b2ba6554ca6194432816444c885908b2096406c80590031ba6344c6418c431876308c60d8a531486284c501899312c6254c48d88c31116220c431884b107620ac34986830c26180c2d185930aa6148c28d84c30946122c2258443087610ac21183cb07160d2c189830b05860a2c129824b0486086c10581d30396068c0cd816302b604cc095811b0146018c01d802ae815d00b8257042e015c00b61d6c1ad825a90b5016842d055a06b409680ad005980b2916502c945920b2256442c7958c2b1456252c455888b10961cac385862b0c16122c215840b051608ac105818b029603ac035804ae21584ab005590aaa154c2a915518aa29544aa88550aaa0d524aa415480a8a5510aa205420a8155022a035404a5294a0292c5250a481486290a5212a3b946928d05192a2d145828aa5152a289450a8925122a235445a8435054a095411a8225028a049405a7804e909cb5394a7284e229c4138526d34d609a51349a6924d129a21320a6214c409861302a6034c0497092e025a44b4096512c8258a4b1095a12ac25524aa095312a525494a8c95112a1a5414a6894c129525294a44948528c25144a249445288250e4a1693c126a24ca4990931125c24b4496492c525624a8494c929525124a14930925924aa49349189229244a48848e891a9232246248b49151226244b488c90f121aa43248549099211a4224838906920aa41348168ee91c4a38647088d291a42340465a8ca5188a30546068b4d16422c145688aa514ca29445268a31145a289450a89e1130225844a28925121a24144628895111a214441a8819102a1ca439087090e021b2434886510c62187430685a90b1215842a485410a62149428c85110a1a141427484d1099212d42528499092a12342288445088210e4216841d07820ee41cc836106a20d34198832505e20b6416282a5052a0a341388255049a08d411681e503a207240e281b9033206340b48151029a04b408a80f101ca036406a80cd015a0274046808900e20153e027c00f089e103c027800ec39d853b08760cec11d403a487480e889d103a187420e681cc039207214e419c8239027200e3c9c6138b27160e291c49388a7110e211c39387070a4e141c2438427080e0a1c1238187024e041c0738067008dc01b4b36926d20d941b1136206c30d859b0a35a06ad4d589ab0352a6a50d491a8935106904d201a2134406860d029a0434066808ce119c033486680cc9199033186620cb4195232a06530c9c1934326064b0c951929324c6494c91192132306450c89191132206438c86990c321663c0c6c18d431a46344c6818ca31906318c6218c3318262c8c5898ac31506288c509898312c624cc46188a31126220c39186c30c86188c2d185330986118c1e1832305a60a8c13182330446070c0d1813301a602cbc817502e605c60b8a17122e225c40b8497052e065a44b4016512c825900b1896212c405820b0296042c065808ac295842aec5550aa8954a2a905510aa095322a6254b0a9415222a425454a89950c2a145424a6914d0298052d0a5814a029285248a48948529085200a2c945828a85124a2414452888510ca19142528465088a0a941328185028a0413ba27304e449c4138627084e049a8134b26924d209a0933126584c6498a131326224c30985930525a44b4096012b525624a6094a929425124a209429284250649e0930125824a2492492412432482490091492252446486490a920c240c481490211d223a047088e011aa234846888ca118c230e46148c1917622d045988b1115822a845448a6114b2292450c89e1131225c44a4892912322384454889910d2216441c87910e221b0435086890ca2190431886210c3218242e885a90b1215842a885310a52146425884a9093211842248441087210241e483b107120d841a8834906620c6416882c90532098412c8229044208240f081d1039206c40d4819902e205a40ac8139023204440708069009200a40048000fd81fa83f307ce0f981eb83d507880f011db83b307440e811c8839047088e091c0a38047000ddc1ba837306e20d901b10361c6c28d831b0435706aa0d4c1a9435146a10d2c1a5034906900d181a2234406850d091a0e340c6808d0019b833506690ccc198a330865a0cb01948328064c0c92192232246440c87190632046400c7918e231a46320c6118b8316462a8c52189a31286230c45188630e461c0c34186230b06148c25184230806090c11182030286048c08180e300c6010c0118002f705c48b8617042d2c5a48b4116582ca05900b1116162c285828b0315a42b2455a8ab115602aa05508a99152a2a485468a8a15122a0c53c0a6014a229145218a38146228a45128a21144028545090a0b140c280c50109d0138426b04d409a4134026484c50989130626044b6096412c025484a589461286250449c0934126024b04950929124c24944910921123824484888910121c2434485890711e023b847308e211b4235846908d11192230c45c08b5116422c445508a9114a226844c8893111a222c43a087210e221b8433086510b42158429884b108e20f041c8835106420b841688231044206840c8816102a204c3ee07910f0c1e083a8874a0e601cb439487280e421c6438a87120e221c3438507030da61b4436086b40d601a8034986920d121a1434186780cc0192432286430c7018c431486250c421880309860d0c14181830186020b9817082da05b00b4816802c905910b14161c2c285760ad015982ad05510a9c15242a285430a7014c8298852d0a5414a4292851a0a321454289850d0a1613d027204dc09a6134426604ca098c131426184b8096412c425604a8094c129425104a1092c1254249848a09121220243847908ec11b0235046908cc119422d045908aa114c227044d0896111c222043c086a10b421504230844106820583dc07980f081dd03aa07480e581c8838e07120e141c1837806d00d501a9035106960d241a3033406640cc41968329064c0c6418a831306200c34185830705f00ba016e02d305a20b3016502c9058c0b0c15d02b505620ab015502a9054c0a9414c8296052a0a4c147028d05160a20143827404e409c4136026a04d20990131026104b409641258246048a091011e0239045a08981118222040e07500e901cc039407180e101c0036806c80d601aa034c06880cb0191031c06240c38185030606040bc017602e405b00b5016602c405700ad0151029c052c0a481450286050409e013a026c04c8098812e025a04a809481250246048808c811502260434086010b020e03e007a00f201dc039807100dc01b4035806980d101a0033006480c50186030405e00ba016c02d405900b1015402a405280a30144026404a8093011a022c043807c00f401e403b007100dc01a4033006500c6016402a8053009a012c0238045007800e801c8036006a00cc019002e005a00ac01500270046008800e0019002a00340008000
def keys (n p: Nat): List Nat:= aV.ids 12 15 known n p
def hall (width n p: Nat): List (Int × Fin 64) :=
  (aV.unpack (6+width) n p).map fun x =>
    (Int.ofNat (x >>> 6),Fin.ofNat 64 (x &&& 63))
def lifts (a b c d n p: Nat): List dM.Lift :=
  (aV.unpack (a+b+c+d) n p).map fun x =>
    ⟨aV.field a x 0,aV.field b (x >>> a) 0,
      aV.field c (x >>> (a+b)) 0,x >>> (a+b+c)⟩
end aF
end
section
namespace bF
abbrev Lit:= Nat × Bool
abbrev Clause:= List Lit
abbrev Gh:= List Clause
abbrev Step:= Lit × Nat
def opposite (l: Lit): Lit:= (l.1, !l.2)
def holds (v: Nat→ Bool) (l: Lit): Prop:= v l.1= l.2
abbrev pU (v: Nat→ Bool) (c: Clause) := ∃ l,l ∈ c∧ holds v l
def Sat (v: Nat→ Bool) (f: Gh): Prop := ∀ c: Clause,c ∈ f→ pU v c
lemma BT {v: Nat→ Bool} {l: Lit} :
    holds v (opposite l) → ¬ holds v l:= by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [holds,opposite]
inductive Source where
  | free
  | mixed (v: Nat)
  | anchor (root v: Nat)
deriving DecidableEq
def Source.extra: Source→ List Lit
  | .free=> []
  | .mixed v=> [(v,true)]
  | .anchor _ v=> [(v,true)]
def Source.guard: Source→ List Lit
  | .free=> []
  | .mixed _=> []
  | .anchor root _=> [(root,true)]
def axz (n: Nat): Lit:= (n / 2,Nat.testBit n 0)
def f5 (xs: List Nat): Clause:= xs.map axz
def ko (xs: List (List Nat)): Gh:= xs.map f5
def bwA: List Nat→ List Step
  | a :: b :: cs=> (axz a,b) :: bwA cs
  | _=> []
def zX (l: Lit): Nat:= 2*l.1+ if l.2 then 1 else 0
lemma E3: Function.Injective zX:= by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [zX] at h ⊢ <;> omega
def oZ (l: Lit) (set: Nat): Nat:= set ||| 2 ^ zX l
def kV (ass: List Lit): Nat:= ass.foldr oZ 0
def rO (v: Nat→ Bool) (set: Nat): Prop :=
  ∀ l,set.testBit (zX l)= true→ holds v l
lemma wL {v: Nat→ Bool} {l: Lit} {s: Nat} (post: holds v l)
    (pre: rO v s): rO v (oZ l s):= by
  intro z hz
  simp only [oZ,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hz
  rcases hz with hz | hz
  · exact pre z hz
  · exact E3 hz ▸ post
lemma qv {v: Nat→ Bool} :
    ∀ ass: List Lit,(∀ l ∈ ass,holds v l)→ rO v (kV ass):= by
  intro ass
  induction ass with
  | nil=> simp [rO,kV]
  | cons a as ih =>
    intro h
    exact wL (h a (by simp)) (ih (fun l hl=> h l (List.mem_cons_of_mem a hl)))
def xT (c: Clause): Nat :=
  c.foldr (fun l z=> oZ (opposite l) z) 0
lemma Ed {c: Clause} {l: Lit} (h: l ∈ c) :
    (xT c).testBit (zX (opposite l))= true:= by
  induction c with
  | nil=> simp at h
  | cons x xs ih =>
    simp only [xT,List.foldr_cons,oZ,Nat.testBit_or,Nat.testBit_two_pow]
    rcases List.mem_cons.mp h with e|e
    · subst l
      simp
    · rw [Bool.or_eq_true]; exact Or.inl (ih e)
lemma Lx {a b n: Nat} (h: a &&& b= a) (hn: a.testBit n= true) :
    b.testBit n= true:= by
  have h' := congrArg (fun z: Nat=> z.testBit n) h
  simp only [Nat.testBit_and,hn,Bool.true_and] at h'
  exact h'
inductive rF
  | value (bits: List Nat)
  | small (f: Gh)
  | join (pivot: Nat) (left right: rF)
def rF.clause: rF→ Nat→ Clause
  | .value xs,_=> f5 xs
  | .small f,i=> f[i]?.getD []
  | .join p l r,i=> if i< p then l.clause i else r.clause i
def rF.base (b: rF) (n: Nat): Gh :=
  (List.range n).map b.clause
def dG (v: Nat→ Bool) (b: rF) (n: Nat): Prop :=
  ∀ i< n,pU v (b.clause i)
lemma a0T {v: Nat→ Bool} {b: rF} {n: Nat} (h: Sat v (b.base n)) :
    dG v b n:= by
  intro i hi
  exact h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
def vX (b: rF) (n: Nat): List Step→ Nat→ Nat→ Bool
  | [],set,i =>
    let mask:= xT (b.clause i)
    decide (i< n) && (mask &&& set == mask)
  | (l,index)::steps,set,i =>
    let mask:= xT (b.clause index)
    decide (index< n) &&
      (mask &&& oZ (opposite l) set == mask) &&
      vX b n steps (oZ l set) i
lemma ai9 {v: Nat→ Bool} {b: rF} {n: Nat} (hb: dG v b n) :
    ∀ (st: List Step) (set last: Nat),rO v set →
      vX b n st set last= true→ False:= by
  intro st
  induction st with
  | nil =>
    intro set last hv hc
    simp only [vX,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    obtain ⟨l,hl,hh⟩ := hb last hc.1
    exact BT (hv _ (Lx hc.2 (Ed hl))) hh
  | cons s st ih =>
    rcases s with ⟨l,index⟩
    intro set last hv hc
    simp only [vX,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    have hh: holds v l:= by
      obtain ⟨z,hz,hzv⟩ := hb index hc.1.1
      have hx:= Lx hc.1.2 (Ed hz)
      simp only [oZ,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hx
      rcases hx with h | h
      · exact False.elim (BT (hv _ h) hzv)
      · have e:= congrArg opposite (E3 h)
        have inv (x: Lit): opposite (opposite x)= x:= by rcases x with ⟨i,t⟩; cases t <;> rfl
        rw [inv,inv] at e
        exact e.symm ▸ hzv
    exact ih _ _ (wL hh hv) hc.2
abbrev nO:= List Step × Nat
def e9 (xs: List Nat) (last: Nat): nO:= (bwA xs,last)
def oX (b: rF) (ass: List Lit): Nat→ List nO→ Bool
  | _,[]=> true
  | i,s::ss =>
    vX b i s.1 (kV ((b.clause i).map opposite ++ ass)) s.2 &&
      oX b ass (i+1) ss
lemma kR {v: Nat→ Bool} {b: rF} {ass: List Lit}
    (ha : ∀ z ∈ ass,holds v z) :
    ∀ (ss: List nO) (n: Nat),dG v b n→ oX b ass n ss= true →
      dG v b (n+ss.length):= by
  intro ss
  induction ss with
  | nil=> intro n hb _; exact hb
  | cons s ss ih =>
    intro n hb hc
    simp only [oX,Bool.and_eq_true] at hc
    have hn: pU v (b.clause n):= by
      apply Classical.byContradiction
      intro hn
      refine ai9 hb s.1 _ s.2 (qv _ ?_) hc.1
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        have h : ¬ holds v u:= fun hv=> hn ⟨u,hu,hv⟩
        rcases u with ⟨i,k⟩
        cases k <;> cases hv: v i
        · exact (h hv).elim
        · exact hv
        · exact hv
        · exact (h hv).elim
      · exact ha _ hz
    have hb' : dG v b (n+1):= by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
      · exact hb _ h
      · exact hn
    have eq: n+ (s::ss).length= (n+1)+ss.length:= by simp; omega
    rw [eq]
    exact ih (n+1) hb' hc.2
lemma Dd {v: Nat→ Bool} {b: rF} {n: Nat} {ass: List Lit}
    (ha : ∀ z ∈ ass,holds v z) (hb: dG v b n) (st: nO)
    (hc: vX b n st.1 (kV ass) st.2= true): False :=
  ai9 hb st.1 _ _ (qv _ ha) hc
structure aaI where
  trail: List Step
  conflict: Nat
def ProofTreePacked.leaf (steps: List Nat) (last: Nat): aaI :=
  ⟨bwA steps,last⟩
def aaI.check (r: aaI) (f: Gh) (ass: List Lit): Bool :=
  vX (.small f) f.length r.trail (kV ass) r.conflict
lemma aaI.sound {v: Nat→ Bool} {f: Gh} (h: Sat v f)
    (r: aaI) (ass: List Lit) (ha : ∀ l ∈ ass,holds v l)
    (hc: r.check f ass= true): False:= by
  have hs: dG v (.small f) f.length:= by
    intro i hi
    simp only [rF.clause,List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)
  exact ai9 hs r.trail _ r.conflict (qv _ ha) hc
structure QW where
  source: Source
  rootLits: List Lit
  inner: Gh
def QW.learned (L: QW): Clause :=
  (L.rootLits ++ L.source.guard).map opposite
def Models (w: Nat→ Bool) (L: QW): Prop :=
  (∀ l ∈ L.source.guard,holds w l) →
    ∃ v: Nat→ Bool,Sat v L.inner∧ (∀ l ∈ L.rootLits,holds w l→ holds v l) ∧
      ∀ l ∈ L.source.extra,holds v l
lemma adW {v: Nat→ Bool} {l: Lit} (h : ¬holds v (opposite l)) :
    holds v l:= by
  rcases l with ⟨n,c⟩
  cases c <;> cases h' : v n <;> simp_all [holds,opposite]
structure Replay where
  required: Gh
  kL: List QW
  proof: aaI
def aBT (L: QW): Prop :=
  ∀ v: Nat→ Bool,Sat v L.inner →
    (∀ l ∈ L.source.extra ++ L.rootLits,holds v l)→ False
lemma l9 {w: Nat→ Bool} {L: QW} (ok: aBT L) (h: Models w L) :
    ∃ l ∈ L.learned,holds w l:= by
  classical
  apply Classical.byContradiction
  intro no
  have got (x: Lit) (hx: x ∈ L.rootLits ++ L.source.guard): holds w x :=
    adW (fun hz=> no ⟨opposite x,List.mem_map.mpr ⟨x,hx,rfl⟩,hz⟩)
  obtain ⟨v,hv,hagree,hfoot⟩ := h (fun l hl=> got l (List.mem_append_right _ hl))
  apply ok v hv
  intro l hl
  rcases List.mem_append.mp hl with hx | hx
  · exact hfoot l hx
  · exact hagree l hx (got l (List.mem_append_left _ hx))
lemma dE3 {R: Replay} {w: Nat→ Bool}
    (checked: R.proof.check (R.required ++ R.kL.map QW.learned) []= true)
    (refutes : ∀ L ∈ R.kL,aBT L)
    (required: Sat w R.required) (actual : ∀ L ∈ R.kL,Models w L): False:= by
  apply aaI.sound (v:= w) ?_ R.proof [] (by simp) checked
  intro cl hcl
  rcases List.mem_append.mp hcl with hr | hl
  · exact required cl hr
  · obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hl
    exact l9 (refutes L hL) (actual L hL)
end bF
end
section
namespace d6
abbrev Col:= Fin 6
structure Data where
  root: Nat
  witness: Nat
  width: Nat
  globalPack: Nat
  coeff: Nat→ Int
  compat: Nat→ Nat
  templateSize: Nat
  templates: Nat→ Nat × Nat × Nat
  actionSize: Nat
  actions: Nat→ Nat × Bool
  inputs: List Nat
  states: List Nat
  stateBits: Nat
  keyBits: Nat
def cells: Array Nat := #[1,2,3,4,5,8,9,10,11,15,16,17,22,23,29]
def color (p i: Nat): Nat:= Nat.mod (p / 6^i) 6
def edge (a b: Nat): Nat :=
  let x:= min a b
  let y:= max a b
  x*(11-x)/2+ y-x-1
def token (D: Data) (n i: Nat): Nat:= (n >>> (D.width*i)) &&& (2^D.width-1)
def aCB (x: Nat): Int :=
  let v:= Int.ofNat (x/2)
  if x.testBit 0 then -v else v
def eK9 (dict w scale i: Nat): Int :=
  let x:= (dict >>> (w*i)) &&& (2^w-1)
  let d:= x / 262144+ 1
  let n:= (Nat.mod x 262144) / 2
  let v:= Int.ofNat (n* (scale / d))
  if x.testBit 0 then -v else v
def getInt (D: Data) (n i: Nat): Int :=
  D.coeff (token D n i)
def val (D: Data) (a b c: Nat): Int:= getInt D D.globalPack (36*a+6*b+c)
def permits (u a b: Nat): Bool:= a == b || u.testBit (edge a b)
def sW (D: Data) (i: Nat): Bool :=
  let (u,v,P):= D.templates i
  let x:= fun a b=> getInt D P (6*a+b)
  decide (((List.range 18).map (fun k=> getInt D P k)).sum≤ 0) &&
    (List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        !permits D.root a b ||
          (List.range 6).all (fun c =>
            !(permits u a c && permits v b c) || decide (val D a b c≤ x 0 a+ x 1 b+ x 2 c))))
def mapped (m p: Nat): Nat :=
  (List.range 15).foldl (fun s i =>
    if m.testBit i then
      let c:= cells[i]?.getD 1
      s ||| 2^(edge (color p (c/6)) (color p (Nat.mod c 6)))
    else s) 0
def yW (p: Nat): Bool :=
  (List.range 6).all (fun a=> (List.range 6).all (fun b =>
    ((a == b) == (color p a == color p b)))) &&
    (List.range 6).all (fun b=> (List.range 6).any (fun a=> color p a == b))
def Dl (D: Data) (i: Nat): Bool :=
  let (p,flip):= D.actions i
  let c:= color p
  yW p && mapped D.root p == D.root &&
    (List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        (List.range 6).all (fun k =>
          token D D.globalPack (36*a+6*b+k) ==
            (if flip then token D D.globalPack (36*c b+6*c a+c k)
            else token D D.globalPack (36*c a+6*c b+c k)))))
def b8b (r: Nat): Nat:= Nat.mod r 32768
def e7M (r: Nat): Nat:= Nat.mod (r/32768) 2048
def dFr (r: Nat): Nat:= r / 67108864
def paired (D: Data) (u: Nat): Nat :=
  (List.range 15).foldl (fun s i=> if u.testBit i then s &&& D.compat i else s) 32767
def a0S (D: Data) (r: Nat): Bool :=
  let u:= b8b r
  let v:= paired D u
  let ia:= e7M r
  let it:= dFr r
  let (p,fl):= D.actions ia
  let (x,y,_):= D.templates it
  let a:= mapped u p
  let b:= mapped v p
  decide (ia< D.actionSize∧ it< D.templateSize) &&
    (if fl then a == y && b == x else a == x && b == y)
def Ga (D: Data) (a b: Nat): Int:= ((List.range 6).map (val D a b)).sum
def positive (D: Data): Bool :=
  let c:= cells[D.witness]?.getD 1
  let a:= c / 6
  let b:= Nat.mod c 6
  (List.range 6).all (fun i=> (List.range 6).all (fun j=> decide (0≤ Ga D i j))) &&
    D.root.testBit D.witness && decide (0< Ga D a b) && decide (0< Ga D b a)
def qI (l: List Nat): Nat:= l.foldr (fun u n=> (1 <<< u) ||| n) 0
def closed (D: Data) (u: Nat): Bool :=
  (List.range 15).all fun i=> D.stateBits.testBit (u &&& D.compat i)
def a0A (D: Data) (u v: Nat): Bool :=
  (List.range 15).all fun i =>
    let e:= cells[i]?.getD 1
    let a:= e/6
    let b:= Nat.mod e 6
    !D.root.testBit i || (List.range 6).any (fun c =>
      (permits u a c && permits v b c) || (permits u b c && permits v a c))
def ready (D: Data) (u: Nat): Bool :=
  !(a0A D u (paired D u)) || D.keyBits.testBit u
structure aBR (D: Data): Prop where
  root_bound: D.root< 32768
  witness_bound: D.witness< 15
  positive: positive D= true
  all_actions : ∀ i,i< D.actionSize→ Dl D i= true
  all_templates : ∀ i,i< D.templateSize→ sW D i= true
  all_inputs : ∀ r,r ∈ D.inputs→ a0S D r= true
  all_states : ∀ u,u ∈ D.states→ (closed D u= true∧ ready D u= true)
  FU: D.stateBits= qI D.states
  a5Y: D.keyBits= qI (D.inputs.map b8b)
  base: D.stateBits.testBit 32767= true
def emU (f: Nat→ Bool) (n k: Nat): Bool :=
  (List.range 4).all (fun i=> let j:= 4*k+i; if j< n then f j else true)
lemma euB (f: Nat→ Bool) (n b: Nat) (hn: n< b)
    (h: emU f b (n/4)= true): f n= true:= by
  have hh:= List.all_eq_true.mp h (Nat.mod n 4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he: 4* (n/4)+ Nat.mod n 4= n:= (Nat.add_comm _ _).trans (Nat.mod_add_div n 4)
  rw [he,ite_eq_left hn] at hh
  exact hh
end d6
end
section
namespace gX.Cover
open dD
def colors: List Col:= List.finRange 6
private def bx0: Nat→ List Col→ List (List Col)
  | 0,_=> [[]]
  | n+1,cs=> cs.flatMap (fun c=> (bx0 n (cs.erase c)).map (c :: ·))
def choices (n: Nat): List (List Col):= (bx0 n colors).map List.reverse
private lemma dKZ {cs xs: List Col} (h: xs.Perm cs) :
    xs ∈ bx0 xs.length cs:= by
  induction xs generalizing cs with
  | nil=> simp [bx0]
  | cons c xs ih =>
    have hc: c ∈ cs:= h.mem_iff.mp (by simp)
    have he: xs.Perm (cs.erase c):= by simpa using h.erase c
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨xs,ih he,rfl⟩⟩
def F5 (xs: List Col) (i: Col): Col:= xs[i.val]?.getD 0
lemma K6 (f: Col→ Col) (i: Col): F5 (colors.map f) i= f i:= by
  simp [F5,colors]
lemma a8I {f: Col→ Col} (fi: Inj f): colors.map f ∈ choices 6:= by
  classical
  have inj: Function.Injective f:= fun _ _ h=> fi _ _ h
  have surj: Function.Surjective f:= Finite.surjective_of_injective inj
  have hd: colors.Nodup:= List.nodup_finRange 6
  have hn: (colors.map f).Nodup:= by
    change (colors.map f).Pairwise (· ≠ ·)
    exact List.Pairwise.map f (fun _ _ h he=> h (inj he)) hd
  have hp: List.Perm (colors.map f) colors:= by
    apply (List.perm_ext_iff_of_nodup hn hd).mpr
    intro k
    constructor
    · intro _
      simp [colors]
    · intro _
      obtain ⟨i,hi⟩ := surj k
      exact List.mem_map.mpr ⟨i,by simp [colors],hi⟩
  have hr: (colors.map f).reverse.Perm colors:= (List.reverse_perm _).trans hp
  refine List.mem_map.mpr ⟨(colors.map f).reverse,?_,List.reverse_reverse _⟩
  simpa [colors] using dKZ hr
def sides: List (Col × Col):= colors.flatMap (fun a=> (colors.filter (a < ·)).map (a, ·))
def pull (n: Nat) (f: Col→ Col): Nat :=
  sides.foldl (fun w p=> if adjacent n (f p.1) (f p.2)
    then w ||| (1 <<< jB p.1 p.2) else w) 0
def aCm (ns: List Nat): Nat:= ns.foldl (fun w n=> w ||| (1 <<< n)) 0
def jO: Nat→ Nat→ List Nat
  | 0,_=> [0]
  | k+1,w =>
    let prev:= jO k w
    if w.testBit k then prev ++ prev.map (· + (1 <<< k)) else prev
lemma Bz (k w v: Nat) (hv: v< 2^k)
    (hw : ∀ i< k,v.testBit i= true→ w.testBit i= true) :
    v ∈ jO k w:= by
  induction k generalizing v with
  | zero =>
    have e: v= 0:= by simpa using hv
    simp [jO,e]
  | succ k ih =>
    have hr: HMod.hMod v (2^k)< 2^k:= Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm:= ih (HMod.hMod v (2^k)) hr (by
      intro i hi bit
      apply hw i (by omega)
      simpa [Nat.testBit_mod_two_pow,hi] using bit)
    have hb: v< 2^k+ 2^k:= by
      simpa [Nat.pow_succ,Nat.mul_two] using hv
    by_cases hsmall: v< 2^k
    · rw [Nat.mod_eq_of_lt hsmall] at hm
      simp only [jO]
      split
      · exact List.mem_append_left _ hm
      · exact hm
    · have sum: v= 2^k+ HMod.hMod v (2^k):= by
        have ve: v= 2^k+ (v-2^k):= by omega
        have lo: v - 2^k< 2^k:= by omega
        conv=> rhs; arg 2; arg 1; rw [ve]
        simp [Nat.add_mod_left,Nat.mod_eq_of_lt lo]
        omega
      have bk: v.testBit k= true:= by
        conv=> lhs; arg 1; rw [sum]
        simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
      have bw:= hw k (by omega) bk
      simp only [jO,bw, ↓reduceIte,List.mem_append]
      apply Or.inr
      apply List.mem_map.mpr
      exact ⟨_,hm,by rw [Nat.one_shiftLeft]; omega⟩
end gX.Cover
end
section
open nI bY eD dD d5 jG eW
namespace bF
open cP
lemma bmL (S: Finset (Words 2)) :
    CJ S= b9 S 0 1:= by
  classical
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [CJ,b9,Gk,List.mem_map,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hab,hm⟩,hk⟩
    exact ⟨![a,b],⟨hm,hab⟩,hk⟩
  · rintro ⟨q,⟨hq,hn⟩,he⟩
    have eq : ![q 0,q 1]= q:= (finTwoArrowEquiv Col).injective (Prod.ext rfl rfl)
    exact ⟨(q 0,q 1),⟨hn,eq.symm ▸ hq⟩,he⟩
lemma dKY (T: Finset (Words 3)) :
    b9 (face (Equiv.refl (Fin 3)) T) 0 1= b9 T 0 1:= by
  classical
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  apply Bool.eq_iff_iff.mpr
  have step (x y: Col): BZ (face (Equiv.refl (Fin 3)) T) 0 1 x y ↔
      BZ T 0 1 x y:= by
    constructor
    · rintro ⟨q,hq,hx,hy⟩
      have ha : ∃ l: Col,(Fin.snoc q l ∘ (Equiv.refl (Fin 3)).symm) ∈ T :=
        (Finset.mem_filter.mp hq).2
      obtain ⟨l,hl⟩ := ha
      exact ⟨Fin.snoc q l,by simpa [Function.comp_def] using hl,hx,hy⟩
    · rintro ⟨q,hq,hx,hy⟩
      refine ⟨Fin.init q, ?_,hx,hy⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,q (Fin.last 2),?_⟩
      change Fin.snoc (Fin.init q) (q (Fin.last 2)) ∈ T
      rw [Fin.snoc_init_self]
      exact hq
  simp only [gP,step]
def aj0 (a: Fin 3): Equiv.Perm (Fin 4) :=
  (Equiv.swap 1 (Fin.last 3)).trans (Equiv.swap 0 a.castSucc)
lemma bPO (a: Fin 3) :
    aj0 a (Fin.castSucc (0: Fin 3))= a.castSucc ∧
      aj0 a (Fin.castSucc (1: Fin 3))= Fin.last 3:= by
  have h : ∀ a: Fin 3,aj0 a (Fin.castSucc (0: Fin 3))= a.castSucc ∧
      aj0 a (Fin.castSucc (1: Fin 3))= Fin.last 3:= by decide +kernel
  exact h a
lemma QD {μ: Dist} {caps: Set Nat} {L: CZ} {p: Profile 4}
    (hp: og μ keyOf (tracked caps L) p) (a: Fin 3) :
    b9 (support p) a.castSucc (Fin.last 3) ∈ caps:= by
  have h:= hp.2.2.2 (aj0 a) (Equiv.refl (Fin 3))
  change CJ (face (Equiv.refl (Fin 3)) (face (aj0 a) (support p))) ∈ caps at h
  rw [bmL,dKY,Xo,(bPO a).1,(bPO a).2] at h
  exact h
def axk (d: Data) (a: Fin 3) (es: List (Fin 15)): Clause :=
  es.map (fun e: Fin 15=> (link d a e,false))
lemma WT {d: Data} {T: Finset (Words 4)} {R: Nat→ Option yD}
    {caps: Set Nat} (a: Fin 3) (es: List (Fin 15)) (downward: Downward caps)
    (upper: b9 T a.castSucc (Fin.last 3) ∈ caps)
    (ban: dW (es.map Fin.val) ∉ caps)
    (links : ∀ e ∈ es,R (link d a e)= none) :
    pU (kB d T R) (axk d a es):= by
  classical
  have someBit : ∃ e ∈ es,(b9 T a.castSucc (Fin.last 3)).testBit e.val= false:= by
    apply Classical.byContradiction
    intro h
    apply ban
    refine downward _ _ ((l7 _ _).2 ?_) upper
    intro e he
    obtain ⟨f,hf,hfe⟩ := List.mem_map.mp ((Gk _ _).mp he)
    rw [← hfe]
    cases z: (b9 T a.castSucc (Fin.last 3)).testBit f.val
    · exact False.elim (h ⟨f,hf,z⟩)
    · rfl
  obtain ⟨e,he,ho⟩ := someBit
  refine ⟨(link d a e,false),List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
  change kB d T R (link d a e)= false
  rw [cIr a e (links e he)]
  exact aTO a e ((l7 _ _).2 fun _ h=> h) ho
end bF
end
section
namespace gX
abbrev BH:= Nat × Nat
structure Dual where
  weights: List Int
  tag: Nat
  pairs: List BH
def coord (z axis: Nat): Nat :=
  if axis= 0 then z / 36 else if axis= 1 then Nat.mod (z / 6) 6 else Nat.mod z 6
def edge (a b: Nat): Nat :=
  if a= b then 15 else
    let i:= min a b
    (i* (11 - i)) / 2+ (max a b - i - 1)
def k5 (q: Nat) (i j: Nat): Nat:= edge (coord q i) (coord q j)
def admitted (u v q: Nat): Bool :=
  let e:= k5 q 0 1
  let f:= k5 q 0 2
  let g:= k5 q 1 2
  (decide (coord q 0< 3) != decide (coord q 1< 3)) &&
    (1884: Nat).testBit e && ((f == 15) || u.testBit f) && ((g == 15) || v.testBit g)
def required (u v t: Nat): Bool :=
  if t< 15 then (1884: Nat).testBit t
  else if t< 17 then true
  else if t< 32 then u.testBit (t-17)
  else t< 47 && v.testBit (t-32)
def hit (t q: Nat): Bool :=
  if t< 15 then k5 q 0 1 == t
  else if t= 15 then (decide (coord q 0< 3) == decide (coord q 2< 3))
  else if t= 16 then (decide (coord q 0< 3) != decide (coord q 2< 3))
  else if t< 32 then k5 q 0 2 == t-17
  else k5 q 1 2 == t-32
def weight (d: Dual) (j i: Nat): Int:= d.weights[3*i+j]?.getD 0
def score (d: Dual) (q: Nat): Int :=
  weight d 0 (coord q 0)+ weight d 1 (coord q 1)+ weight d 2 (coord q 2)
def budget (d: Dual): Int :=
  ((List.range 3).map (fun j=> ((List.range 6).map (fun i=> weight d j i)).sum)).sum
def bad (d: Dual) (q: Nat): Bool:= decide (score d q< (if hit d.tag q then 1 else 0))
def e7X (d: Dual): List Nat :=
  (List.range 216).filter (fun q=> admitted 32767 32767 q && bad d q)
def test (d: Dual): Bool :=
  decide (budget d≤ 0) &&
    (let xs:= e7X d
     d.pairs.all (fun p=> required p.1 p.2 d.tag && xs.all (fun q => !admitted p.1 p.2 q)))
lemma eJQ {d: Dual} (h: test d= true) {u v: Nat} (hp: (u,v) ∈ d.pairs) :
    budget d≤ 0∧ required u v d.tag= true ∧
      ∀ q< 216,admitted 32767 32767 q= true→ admitted u v q= true →
      (if hit d.tag q then 1 else 0)≤ score d q:= by
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
  have hpair:= Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ha) (u,v) hp)
  refine ⟨of_decide_eq_true hb,hpair.1, ?_⟩
  intro q hq hbase hadm
  apply Int.not_lt.mp
  intro hbad
  have hmem: q ∈ e7X d:= List.mem_filter.mpr
    ⟨List.mem_range.mpr hq,Bool.and_eq_true_iff.mpr ⟨hbase,decide_eq_true hbad⟩⟩
  have he:= List.all_eq_true.mp hpair.2 q hmem
  simp [hadm] at he
end gX
end
section
namespace jf
open Finset dD bY eW dM.Num
private lemma aoW {i j: Fin 15} (d: a8z i j) :
    Disjoint (colors (edge i)) (colors (edge j)):= by
  rw [Finset.disjoint_left]
  intro a hi hj
  simp only [colors,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact d.1 (hi.symm.trans hj)
  · exact d.2.1 (hi.symm.trans hj)
  · exact d.2.2.1 (hi.symm.trans hj)
  · exact d.2.2.2 (hi.symm.trans hj)
lemma uY {S: Finset (Words 3)} {m: Nat} {i j: Fin 15}
    (safe: sI S) (root: b9 S 0 1= m)
    (hi: (b9 S 0 2).testBit i.val= true)
    (hj: (b9 S 1 2).testBit j.val= true) :
    (je m i).testBit j.val= true:= by
  rw [djJ]
  let k:= forbidden i j
  rcases ckj i j with no | ⟨hk,dij,dik,djk⟩
  · simp [no]
  have forward {a b: Fin 3} {t: Fin 15} (h: (b9 S a b).testBit t.val= true) :
      edge t ∈ Dk S a b:= by
    obtain ⟨lt,idx⟩ := Bn t
    rw [← Ya _ _ _ _ lt]
    simp [adjacent,lt.ne,idx,h]
  have rev {a b: Fin 3} {t: Fin 15} (h: (b9 S a b).testBit t.val= true) :
      edge t ∈ Dk S b a:= by
    obtain ⟨lt,idx⟩ := Bn t
    rw [← abM _ _ _ _ lt]
    simp [adjacent,lt.ne,idx,h]
  have zero: m.testBit k.val= false:= by
    apply Bool.eq_false_of_not_eq_true
    intro hk'
    exact safe _ (forward hj) _ (rev hi)
      ⟨edge k,forward (root.symm ▸ hk'),(aoW dij).symm,
        aoW djk,aoW dik⟩
  have bit: forbid i j= 1 <<< k.val:= hk
  rw [bit,Nat.shiftLeft_eq,Nat.one_mul]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases same: p= k.val
  · subst p; simp [zero]
  · simp [same,Ne.symm same]
lemma vZ {m n: Nat} {a b: Col}
    (h : ∀ i: Fin 15,m.testBit i.val= true→ n.testBit i.val= true)
    (he: permits m a b= true): permits n a b= true:= by
  by_cases same: a= b
  · simp [permits,same]
  · have i:= a5V a b same
    have eqf: (a == b)= false:= Bool.eq_false_of_not_eq_true (fun h=> same (beq_iff_eq.mp h))
    simp only [permits,adjacent,bne,eqf,Bool.not_false,Bool.true_and,Bool.false_or] at he ⊢
    exact h ⟨jB a b,i⟩ he
lemma qz {k: Nat} {S: Finset (Words k)} {q: Words k}
    (h: q ∈ S) (a b: Fin k): permits (b9 S a b) (q a) (q b)= true:= by
  by_cases e: q a= q b
  · simp [permits,e]
  · simp only [permits,Bool.or_eq_true]
    exact Or.inr ((gP _ _ _ _ _).mpr ⟨e,Or.inl ⟨q,h,rfl,rfl⟩⟩)
end jf
end
section
namespace bF
open d5
def abw: List Nat:= kW.abw
lemma aHu {m: Nat} (hm: m ∈ abw): m ∉ jg :=
  kW.b9Z hm
end bF
end
section
open Filter MeasureTheory dD bY eW d5
open scoped ENNReal
namespace eD
noncomputable def qK {m n: ℕ} {f: Col→ Col} (h: Renames m n f) :
    Equiv.Perm Col:= Equiv.ofBijective f ⟨fun i j hi=> h.1 i j hi,h.2.1⟩
def l5 (e: Equiv.Perm Col) (k: ℕ): Equiv.Perm (Words k) where
  toFun q i:= e (q i)
  invFun q i:= e.symm (q i)
  left_inv q:= funext fun i=> e.symm_apply_apply (q i)
  right_inv q:= funext fun i=> e.apply_symm_apply (q i)
def j7 (e: Equiv.Perm Col) (k: ℕ) (p: Profile k): Profile k :=
  fun q=> p ((l5 e k).symm q)
lemma oq (e: Equiv.Perm Col) (k: ℕ) :
    Measurable (j7 e k):= by
  unfold j7
  fun_prop
noncomputable def l6 (e: Equiv.Perm Col) (μ: Dist): Dist :=
  fun k=> (μ k).map (j7 e k)
lemma pC (e: Equiv.Perm Col) (k: ℕ) (p: Profile k) :
    support (j7 e k p)= (support p).map (l5 e k).toEmbedding:= by
  classical
  ext q
  constructor
  · intro hq
    have positive:= (mem_support (p:= j7 e k p) (q:= q)).mp hq
    exact Finset.mem_map.mpr ⟨(l5 e k).symm q,mem_support.mpr positive,
      (l5 e k).apply_symm_apply q⟩
  · intro hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
    apply mem_support.mpr
    change 0< (p ((l5 e k).symm ((l5 e k) w)): ℝ)
    simpa only [Equiv.symm_apply_apply] using mem_support.mp hw
lemma oT (e: Equiv.Perm Col) (k: ℕ)
    (ν: Measure (Profile k)) {A B: Set (Profile k)} (hp: ν A ≠ 0)
    (maps : ∀ p ∈ A,j7 e k p ∈ B) :
    (ν.map (j7 e k)) B ≠ 0:= by
  intro hn
  apply hp
  have sub: A ⊆ j7 e k ⁻¹' B:= fun p hp=> maps p hp
  exact measure_mono_null sub
    (Measure.preimage_null_of_map_null (oq e k).aemeasurable hn)
lemma ayo (e: Equiv.Perm Col) (p: Profile 2) :
    oR (j7 e 2 p)= oR p:= by
  unfold oR
  have rewriteWord (i: Col): (l5 e 2).symm ![i,i] = ![e.symm i,e.symm i]:= by
    funext a
    have ha: a= 0∨ a= 1:= (by decide : ∀ a: Fin 2,a= 0∨ a= 1) a
    rcases ha with rfl | rfl <;> rfl
  simp only [j7,rewriteWord]
  exact e.symm.sum_comp (fun i=> (p ![i,i]: ℝ))
lemma bkJ (e: Equiv.Perm Col) (p: Profile 2) (i j: Col) :
    BZ (support (j7 e 2 p)) 0 1 (e i) (e j) ↔
      BZ (support p) 0 1 i j:= by
  rw [pC]
  constructor
  · rintro ⟨q,hq,hi,hj⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
    exact ⟨w,hw,e.injective hi,e.injective hj⟩
  · rintro ⟨w,hw,hi,hj⟩
    exact ⟨l5 e 2 w,Finset.mem_map.mpr ⟨w,hw,rfl⟩,
      congrArg e hi,congrArg e hj⟩
lemma qA (e: Equiv.Perm Col) (p: Profile 2) :
    Renames (e4 p) (e4 (j7 e 2 p)) e:= by
  refine ⟨fun _ _ h=> e.injective h,e.surjective, ?_⟩
  intro i j
  rw [← gC, ← gC]
  apply Bool.eq_iff_iff.mpr
  simp only [gP,bkJ,e.injective.ne_iff]
lemma Ac (e: Equiv.Perm Col) (p: Profile 2) {m: ℕ}
    (h: Renames (e4 p) m e) (bound: m< 2^15) :
    e4 (j7 e 2 p)= m:= by
  have b: e4 (j7 e 2 p)< 2^15:= by
    rw [← gC]
    exact gJ _ _ _
  apply yI b bound
  intro i j
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  exact ((qA e p).2.2 u v).symm.trans (h.2.2 u v)
lemma akY (e: Equiv.Perm Col) (k: ℕ) (q: Words k) (c: Col) :
    (l5 e (k+1)).symm (Fin.snoc q c) =
      Fin.snoc ((l5 e k).symm q) (e.symm c):= by
  funext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · change e.symm ((Fin.snoc q c: Words (k+1)) (Fin.last k))= _
    simp only [Fin.snoc_last]
  · change e.symm ((Fin.snoc q c: Words (k+1)) i.castSucc)= _
    simp only [Fin.snoc_castSucc]
    rfl
lemma b83 (e: Equiv.Perm Col) {k: ℕ} (q: Words k) (a: Fin k) :
    (l5 e k).symm q a= e.symm (q a):= rfl
lemma akX (e: Equiv.Perm Col) (i j: Col) :
    (l5 e 2).symm ![i,j] = ![e.symm i,e.symm j]:= by
  funext a
  have ha: a= 0∨ a= 1:= (by decide : ∀ a: Fin 2,a= 0∨ a= 1) a
  rcases ha with rfl | rfl <;> rfl
lemma bkK (e: Equiv.Perm Col) (k: ℕ) (p: Profile (k+1)) :
    project k (j7 e (k+1) p)= j7 e k (project k p):= by
  funext q
  apply Subtype.ext
  change min 1 (∑ c: Col,(p ((l5 e (k+1)).symm (Fin.snoc q c)): ℝ)) =
    min 1 (∑ c: Col,(p (Fin.snoc ((l5 e k).symm q) c): ℝ))
  simp only [akY]
  rw [e.symm.sum_comp (fun c=> (p (Fin.snoc ((l5 e k).symm q) c): ℝ))]
lemma acB (e: Equiv.Perm Col) {k: ℕ}
    (p: Profile k) (test: Words k→ Bool) :
    mass (j7 e k p) test= mass p (test ∘ l5 e k):= by
  simp only [mass,Finset.sum_filter,j7,Function.comp_apply]
  simpa only [Equiv.apply_symm_apply] using (l5 e k).symm.sum_comp
    (fun q=> if test (l5 e k q) then (p q: ℝ) else 0)
private lemma Qw (e: Equiv.Perm Col) {k: ℕ}
    (ν: Measure (Profile k)) {density: Profile k→ ℝ≥0∞} (h: Measurable density) :
    ((ν.map (j7 e k)).withDensity density) =
      (ν.withDensity (density ∘ j7 e k)).map (j7 e k):= by
  ext s hs
  have hf:= oq e k
  rw [withDensity_apply _ hs,Measure.map_apply hf hs,withDensity_apply _ (hf hs)]
  exact setLIntegral_map hs h hf
private lemma acA (e: Equiv.Perm Col) {k: ℕ} {p: Profile k}
    (a b: Fin k) {g: a16} (hg: g ∈ Dk (support (j7 e k p)) a b) :
    ∃ v ∈ Dk (support p) a b,(colors v).map e.toEmbedding= colors g:= by
  classical
  obtain ⟨_,hglt,h⟩ := Finset.mem_filter.mp hg
  let u:= e.symm g.1
  let v:= e.symm g.2
  have huv: u ≠ v:= fun he=> (ne_of_lt hglt) (e.symm.injective he)
  have projected: (∃ q ∈ support p,q a= u∧ q b= v) ∨
      (∃ q ∈ support p,q a= v∧ q b= u):= by
    have pull (i j: Col) (hij : ∃ q ∈ support (j7 e k p),q a= i∧ q b= j) :
        ∃ w ∈ support p,w a= e.symm i∧ w b= e.symm j:= by
      obtain ⟨q,hq,ha,hb⟩ := hij
      rw [pC] at hq
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
      have ha' : e (w a)= i:= ha
      have hb' : e (w b)= j:= hb
      exact ⟨w,hw,by rw [← ha',e.symm_apply_apply],by rw [← hb',e.symm_apply_apply]⟩
    exact h.imp (pull _ _) (pull _ _)
  by_cases hlt: u< v
  · exact ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,projected⟩,
      by simp [colors,u,v]⟩
  · have hlt' : v< u:= lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv)
    exact ⟨(v,u),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt',projected.symm⟩,
      by simp [colors,u,v,Finset.pair_comm]⟩
private lemma b82 (e: Equiv.Perm Col) {p: Profile 3}
    (old: a69 (EO p 1 2) (EO p 2 0) (EO p 0 1)) :
    a69 (EO (j7 e 3 p) 1 2)
      (EO (j7 e 3 p) 2 0) (EO (j7 e 3 p) 0 1):= by
  simp only [aCk] at old ⊢
  intro a ha b hb ⟨c,hc,hab,hac,hbc⟩
  obtain ⟨u,hu,eqA⟩ := acA e 1 2 ha
  obtain ⟨v,hv,eqB⟩ := acA e 2 0 hb
  obtain ⟨w,hw,eqC⟩ := acA e 0 1 hc
  have pull {A B: Finset Col} {C D: Finset Col} (eq1: A.map e.toEmbedding= C)
      (eq2: B.map e.toEmbedding= D) (hd: Disjoint C D): Disjoint A B:= by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hc' : e x ∈ C:= eq1 ▸ Finset.mem_map.mpr ⟨x,hx,rfl⟩
    have hd' : e x ∈ D:= eq2 ▸ Finset.mem_map.mpr ⟨x,hy,rfl⟩
    exact Finset.disjoint_left.mp hd hc' hd'
  exact old u hu v hv ⟨w,hw,pull eqA eqB hab,pull eqA eqC hac,pull eqB eqC hbc⟩
private lemma Ly (e: Equiv.Perm Col) (k: ℕ)
    (ν: Measure (Profile (k+1))) :
    (ν.map (j7 e (k+1))).map (project k) =
      (ν.map (project k)).map (j7 e k):= by
  rw [Measure.map_map (qo k) (oq e (k+1)),
    Measure.map_map (oq e k) (qo k)]
  congr 1
  exact funext (bkK e k)
private def aC3 (e: Equiv.Perm Col) (k: ℕ): Profile k ≃ᵐ Profile k where
  toFun:= j7 e k
  invFun:= j7 e.symm k
  left_inv p:= by
    funext q
    unfold j7
    congr 1
    funext i
    exact e.symm_apply_apply (q i)
  right_inv p:= by
    funext q
    unfold j7
    congr 1
    funext i
    exact e.apply_symm_apply (q i)
  measurable_toFun:= oq e k
  measurable_invFun:= oq e.symm k
private lemma awI (e: Equiv.Perm Col) (k: ℕ) (ν: Measure (Profile k))
    {Good: Profile k→ Prop} (h : ∀ᵐ p ∂ν,Good (j7 e k p)) :
    ∀ᵐ p ∂ν.map (j7 e k),Good p:= by
  change ∀ᵐ p ∂ν.map (aC3 e k),Good p
  rw [← (aC3 e k).map_ae]
  exact h
lemma M6 (e: Equiv.Perm Col) (k: ℕ) (ν: Measure (Profile k))
    {P Q: Profile k→ Prop} (h : ∀ᵐ p ∂ν,P p)
    (maps : ∀ p,P p→ Q (j7 e k p)) :
    ∀ᵐ p ∂ν.map (j7 e k),Q p :=
  awI e k ν (h.mono maps)
private lemma cB0 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (e: Equiv.Perm Col) :
    Laws ε (l6 e μ):= by
  classical
  refine ⟨laws.eps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    apply awI
    filter_upwards [laws.total k] with p hp
    unfold j7
    rw [(l5 e k).symm.sum_comp (fun q=> (p q: ℝ))]
    exact hp
  · intro k
    apply awI
    filter_upwards [laws.uniform k] with p hp a c
    rw [acB]
    have test: (fun q: Words k=> decide (q a= c)) ∘ l5 e k =
        (fun q: Words k=> decide (q a= e.symm c)):= by
      funext q
      change decide (e (q a)= c)= decide (q a= e.symm c)
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using e.eq_symm_apply.symm)
    rw [test,hp]
  · intro k
    change ((c7 μ (k+1)).map (j7 e (k+1))).map (project k) =
      (c7 μ k).map (j7 e k)
    rw [Ly,laws.marginal]
  · intro k σ
    change ((c7 μ k).map (j7 e k)).map (JE σ) =
      (c7 μ k).map (j7 e k)
    rw [Measure.map_map (NA σ) (oq e k)]
    have commute: JE σ ∘ j7 e k= j7 e k ∘ JE σ:= rfl
    rw [commute, ← Measure.map_map (oq e k) (NA σ),
      laws.permute]
  · intro k q i
    change (((c7 μ (k+1)).map (j7 e (k+1))).withDensity
      (fun p=> ENNReal.ofReal (p (Fin.snoc q i): ℝ))).map (project k) =
      ((c7 μ k).map (j7 e k)).withDensity
        (fun p=> ENNReal.ofReal ((p q: ℝ)/6))
    have hu: Measurable (fun p: Profile (k+1)=> ENNReal.ofReal (p (Fin.snoc q i): ℝ)) :=
      (measurable_subtype_coe.comp (measurable_pi_apply _)).ennreal_ofReal
    have hv: Measurable (fun p: Profile k=> ENNReal.ofReal ((p q: ℝ)/6)) :=
      ((measurable_subtype_coe.comp (measurable_pi_apply _)).div_const 6).ennreal_ofReal
    rw [Qw e _ hu,Qw e _ hv,Ly]
    simpa only [Function.comp_def,j7,akY] using
      congrArg (fun ν: Measure (Profile k)=> ν.map (j7 e k))
        (laws.anchor k ((l5 e k).symm q) (e.symm i))
  · intro k a J hJ
    let J' := J.map e.symm.toEmbedding
    have mem (c: Col): e c ∈ J↔ c ∈ J' := by
      constructor
      · intro hc
        exact Finset.mem_map.mpr ⟨e c,hc,e.symm_apply_apply c⟩
      · intro hc
        obtain ⟨i,hi,hi'⟩ := Finset.mem_map.mp hc
        have eq: i= e c:= by
          have h: e.symm i= c:= hi'
          simpa using congrArg e h
        exact eq ▸ hi
    let density (J: Finset Col) (p: Profile (k+1)):= ENNReal.ofReal (min
      (mass p (fun q=> decide (q a.castSucc ∈ J) == decide (q (Fin.last k) ∈ J)))
      (mass p (fun q=> decide (q a.castSucc ∈ J) != decide (q (Fin.last k) ∈ J))))
    have hdr: density J ∘ j7 e (k+1)= density J' := by
      funext p
      simp only [density,Function.comp_apply,acB]
      have dec (c: Col): decide (e c ∈ J)= decide (c ∈ J') :=
        Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using mem c)
      congr 2 <;> congr 1 <;> funext q <;>
        simp only [Function.comp_apply,l5,Equiv.coe_fn_mk,dec]
    have hd: Measurable (density J) :=
      ((continuous_mass _).measurable.min (continuous_mass _).measurable).ennreal_ofReal
    change ((c7 μ k).map (j7 e k)).withDensity (fun _=> ENNReal.ofReal ε) ≤
      (((c7 μ (k+1)).map (j7 e (k+1))).withDensity (density J)).map (project k)
    rw [Qw e _ measurable_const,Qw e _ hd,
      Ly,hdr]
    exact Measure.map_mono (laws.mixing k a J' (by simpa [J'] using hJ))
      (oq e k)
  · intro k q r
    change (∫ p,(p q: ℝ)* (p r: ℝ) ∂(c7 μ k).map (j7 e k)) =
      ∫ p, ∏ a,(p ![q a,r a]: ℝ) ∂(c7 μ 2).map (j7 e 2)
    have hl: Measurable (fun p: Profile k=> (p q: ℝ)* (p r: ℝ)):= by fun_prop
    have hr: Measurable (fun p: Profile 2 => ∏ a,(p ![q a,r a]: ℝ)):= by fun_prop
    rw [integral_map (oq e k).aemeasurable hl.aestronglyMeasurable,
      integral_map (oq e 2).aemeasurable hr.aestronglyMeasurable]
    simpa only [j7,akX,b83] using
      laws.rectangles k ((l5 e k).symm q) ((l5 e k).symm r)
  · apply awI
    exact laws.triangle.mono (fun _ hp=> b82 e hp)
  · intro i j
    change (∫ p,(p ![i,j]: ℝ) ∂(c7 μ 2).map (j7 e 2))= 1/36
    have hf: Measurable (fun p: Profile 2=> (p ![i,j]: ℝ)):= by fun_prop
    rw [integral_map (oq e 2).aemeasurable hf.aestronglyMeasurable]
    simpa only [j7,akX] using laws.firstMoment (e.symm i) (e.symm j)
end eD
namespace m9
open eD
lemma yZ {ε: ℝ} {μ: Dist} (h: Laws ε μ) (e: Equiv.Perm Col) :
    Laws ε (l6 e μ):= cB0 h e
lemma a0I {μ: Dist} {m: ℕ} (bound: m< 32768) (e: Equiv.Perm Col)
    (h: c7 (l6 e μ) 2 {p | e4 p= m}= 0) :
    c7 μ 2 {p | Renames (e4 p) m e}= 0:= by
  by_contra nonzero
  have transported:= oT e 2 (c7 μ 2)
    (A:= {p | Renames (e4 p) m e}) (B:= {p | e4 p= m}) nonzero
    (fun p hp=> Ac e p hp bound)
  exact transported h
lemma Ny {ε: ℝ} {μ: Dist} (h: Laws ε μ) {m: ℕ} (bound: m< 32768)
    (exclude : ∀ ν: Dist,Laws ε ν→ c7 ν 2 {p | e4 p= m}= 0) :
    c7 μ 2 {p | ∃ f: Col→ Col,Renames (e4 p) m f}= 0:= by
  have each (e: Equiv.Perm Col): c7 μ 2 {p | Renames (e4 p) m e}= 0 :=
    a0I bound e (exclude _ (yZ h e))
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr each)
  intro p hp
  obtain ⟨f,hf⟩ := hp
  exact Set.mem_iUnion.mpr ⟨qK hf,hf⟩
end m9
end
section
namespace gX.Cover
open dD
def oQ: Nat:= f7.iw
private def ac7: List Nat:= [662,684,920,1884,5905]
private def Jw: Nat:= 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000400010118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000044000001040000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000002000800000000000200080000022000000002000000000000000000000000000000000000000000000000000010200000000000000000000400080000000000000000000000010008000000002000000000400000000000000000000000000000000000000000000000000000120000000000000000000004000800000001000800000000000000000000000020000000040000000000000000000000000000000004000000000000000400000000000000000000044000000004000040000000002000004000000002000110100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000002080000000000000000000000000002002000000000000002080002002000000002000000000000000000000000000000000000000000000408000000000000000000000000000000000010002000000000000000010000080000200000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000004004000100040000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000408000000010000080000000000000000000012000000000000000000000000000000200000000400000000000000000000000000000000000400040040000000040040000000000020000000000000000400000000000000000040000000020000011010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000001012400000010000000000000000000000000000000000000000000000000000006000000000000000000000000000000000100100020002000000000000000000800000000000000100000000000000000000000000000000010000000000000000000000010000000000000104000004000000000100000000800004000010404000000020000000000000000000000000000000000000000000000000000000001000010200000200000000000000600000000000000000000000000000008000000000000001000000000000000000000000000000000001000100040004000000000001000000008000000000000000000000010000000000040000001040400000200000000000000000000000000000000000000010142000000000000080000002000010202000000000000080000002000000102020001000016000000680000006802000080000000000000000400000010000000000000000000001000000004000000000000000000001000000004000000000000000000680400008010000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000002800000000000202000002020000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000004800000000000000000000000000000000000000000000000000000001000000800100020000000000020000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000480000000000000000000000010000008000000000000000000000000000000000010200000000000002000000000400000000000000000000000000000004040000000000000000000100040000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000004040000000004000000000000000404000000000002000000000000000004040000000002000000000000000000000110100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000006000000000000000000000000000000000000000000000000100000000000000800100020002000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000001021400000000000001000000010000000000000000000000000000000000000000000000000000000100000001000000000000001400000040000000400000140040000001000000000800000020000000000000000000000000000000000000000100000000000000000000120000002000000000000006000000000000000800000000000000000000000000000100000000000000000000000000000000000080000000000001041200002000001200200000000000080000001001060000060802000000001200200000060800200800000000000000000001000400040000000000000000000100000001000000000800000000000000000400000000140040000001000000000000020000000000000000000000000004000000000000100000000100000000000000004000000000000000000100000000000608004008000004000000000000100008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000600000000000000001000000000000008000000000000000000000000000000000010200000200000000000000001000000000000000000000000000000000000100000000000006000000000000000800000000000000000000120000002000000000000000000000000000000100000000000000000000000000000000000080000000000000080000011006000600080000000000040112002000000000122002000000000012200006000800082000000000000000000000000000000000000000000000000000000000000002011400000000000000000000000000010000000000000001000000010000000000000000000000000000000000000000000000140000004000000040000000001440000000000001000000010000000000000001000000000008000000200000000000000000000000000104000004000000000000000000000004000000000014400000000000010000000100000000000800010000000000000000020000000000000000000000000400000000001000000000000001000000000600080008400000010000000000000000004000000000000004000000000010080000000000000000000000000000000000000010100000000000010010000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000001010000000000000000010000000001000000000000010000002000000000010000000000000100002000000000000010404000000000000000000000000000100100000000000100000000000000000000100000001000000002000000000100000000000000000140040000001000002000000000000000000000000000000000000000000100000040000000100000000400000000000000000000000000000122001000000004020000010000004002000000000000000000000000000011000000000000010000000000000001000000000000000000014400000000000010000000100000000002000010000000002000000000000000000000000000000000000000010000400000000000000120020010000000020400000010000000000400000000000000000000010000420000000000000000000000000000000000000000000000102020000000100000400000010000002004000000100000000040000001000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def awb: List Nat:= aE.deltas 8 22 662 0xd23071e2a5a1205bd070821161e1b0b1e261e130300
private lemma aUe :
    awb.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awc: List Nat:= aE.deltas 8 22 1361 0x2209191a0d7504384050020436202b1527a5123e0300
private lemma aUf :
    awc.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awd: List Nat:= aE.deltas 8 22 2245 0x608720c305420232948020c1e17ad1a22227a030400
private lemma aUg :
    awd.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awe: List Nat:= aE.deltas 9 22 3217 0xa1e250f05c094f820680c3a0120008240a0701b168e02600
private lemma aUh :
    awe.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awf: List Nat:= aE.deltas 7 22 4387 0x202d3db4318c0b81046c816938f9d73c4c04700
private lemma aUi :
    awf.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awg: List Nat:= aE.deltas 8 22 5328 0x413010e1006fc090402724020bc021c202a02043600
private lemma aUj :
    awg.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awh: List Nat:= aE.deltas 8 22 6220 0x1c7d913c1b040a010f010e310a04030c2903040c2d00
private lemma aUk :
    awh.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awi: List Nat:= aE.deltas 10 22 6836 0x4060340b064360462a1ec011143923c0706045250360043e15c00
private lemma aUl :
    awi.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awj: List Nat:= aE.deltas 7 22 8408 0x861c2a98e2149025929810c3cdf7b6490a700
private lemma aUm :
    awj.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def awk: List Nat:= aE.deltas 8 22 9285 0x91370606031419030c321f0c06011701060a25030c00
private lemma aUn :
    awk.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alk: List Nat:= aE.deltas 8 22 9875 0x3a20e0203c021c201a020c1e251ea554031c3b013e00
private lemma aMV :
    alk.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alm: List Nat:= aE.deltas 10 22 10884 0x203111c080a459010088ac7b004c50e40f03c10135041e00701400
private lemma aMW :
    alm.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def aln: List Nat:= aE.deltas 10 22 12674 0x3c300be091ec0318c1923c070e027200081480e1c806400080a000
private lemma aMX :
    aln.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alo: List Nat:= aE.deltas 10 22 14471 0x130010080904c0b057220087e0083202018020288007b00ce306400
private lemma aMY :
    alo.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alp: List Nat:= aE.deltas 7 22 16596 0xf1d0e208940404d810474082144a29eb08ab00
private lemma aMZ :
    alp.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alq: List Nat:= aE.deltas 8 22 17161 0x90100e1032215f2e1e060819a1080205361e15070800
private lemma aN0 :
    alq.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alr: List Nat:= aE.deltas 8 22 18003 0x4a3f88603806182a211516060821e91407183b017e00
private lemma aN1 :
    alr.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def als: List Nat:= aE.deltas 10 22 19109 0x303110c4c09419010088acfd200340200300c1e368012240c03c00
private lemma aN2 :
    als.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alu: List Nat:= aE.deltas 10 22 20838 0x54160be052bc0c0480e2c8024a00708c1515c031f0232401003000
private lemma aN3 :
    alu.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alv: List Nat:= aE.deltas 11 22 22693 0xa02902e094088040110ac7c0060e40301e006024030120b700e23c07800
private lemma aN4 :
    alv.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alw: List Nat:= aE.deltas 8 22 24806 0x24d507530f630d2627da03570f230d66238840580400
private lemma aN5 :
    alw.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def alx: List Nat:= aE.deltas 11 22 26153 0x40040024020020018448009b8040340181d0022c20103a00e0640380d000
private lemma aN6 :
    alx.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def aly: List Nat:= [29185,29697,30721]
private lemma aN7 :
    aly.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  decide +kernel
private def a6d: List Nat :=
  awb ++
  awc ++
  awd ++
  awe ++
  awf ++
  awg ++
  awh ++
  awi ++
  awj ++
  awk ++
  alk ++
  alm ++
  aln ++
  alo ++
  alp ++
  alq ++
  alr ++
  als ++
  alu ++
  alv ++
  alw ++
  alx ++
  aly
private lemma aTC: aCm a6d= Jw:= by decide +kernel
private lemma cxu :
    a6d.all (fun g=> (jO 15 g).all oQ.testBit)= true:= by
  simp only [a6d,List.all_append,
    aUe,
    aUf,
    aUg,
    aUh,
    aUi,
    aUj,
    aUk,
    aUl,
    aUm,
    aUn,
    aMV,
    aMW,
    aMX,
    aMY,
    aMZ,
    aN0,
    aN1,
    aN2,
    aN3,
    aN4,
    aN5,
    aN6,
    aN7,Bool.and_self]
private lemma cj2 :
    (choices 6).all (fun xs=> Jw.testBit (pull 662 (F5 xs)))= true:= by decide +kernel
private lemma cj3 :
    (choices 6).all (fun xs=> Jw.testBit (pull 684 (F5 xs)))= true:= by decide +kernel
private lemma cj4 :
    (choices 6).all (fun xs=> Jw.testBit (pull 920 (F5 xs)))= true:= by decide +kernel
private lemma bZB :
    (choices 6).all (fun xs=> Jw.testBit (pull 1884 (F5 xs)))= true:= by decide +kernel
private lemma bZC :
    (choices 6).all (fun xs=> Jw.testBit (pull 5905 (F5 xs)))= true:= by decide +kernel
private lemma b9L: (choices 6).all (fun xs =>
    ac7.all (fun n=> Jw.testBit (pull n (F5 xs))))= true:= by
  apply List.all_eq_true.mpr
  intro xs hx
  apply List.all_eq_true.mpr
  intro n hn
  simp only [ac7,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp cj2 xs hx
  · exact List.all_eq_true.mp cj3 xs hx
  · exact List.all_eq_true.mp cj4 xs hx
  · exact List.all_eq_true.mp bZB xs hx
  · exact List.all_eq_true.mp bZC xs hx
private lemma ab5 (ns: List Nat) (z i: Nat) :
    (ns.foldl (fun w n=> w ||| (1 <<< n)) z).testBit i= true↔ z.testBit i= true∨ i ∈ ns:= by
  induction ns generalizing z with
  | nil=> simp
  | cons n ns ih =>
    change (ns.foldl _ (z ||| 1 <<< n)).testBit i= true↔ _
    rw [ih]
    simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      List.mem_cons,or_assoc,eq_comm (a:=n) (b:=i)]
private lemma aUc {n: Nat} (hn: n ∈ ac7) {f: Col→ Col} (fi: Inj f) :
    pull n f ∈ a6d:= by
  have ok:= List.all_eq_true.mp (List.all_eq_true.mp b9L _ (a8I fi)) n hn
  have se: F5 (colors.map f)= f:= funext (K6 f)
  rw [se, ← aTC] at ok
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
lemma awa {m n: Nat} {g: Fin 32768} {f: Col→ Col}
    (sub: m &&& g.val= m) (hn: n ∈ ac7) (hr: Renames g.val n f) :
    oQ.testBit m= true:= by
  obtain ⟨inj,_,ren⟩ := hr
  have hm: m< 32768:= by
    have h: m &&& g.val≤ g.val:= Nat.and_le_right
    rw [sub] at h
    omega
  apply List.all_eq_true.mp (List.all_eq_true.mp cxu _ (aUc hn inj)) m
  apply Bz _ _ _ hm
  intro e he bm
  have bg: g.val.testBit e= true:= by
    have same:= congrArg (fun y: Nat=> y.testBit e) sub
    simpa [bm] using same
  obtain ⟨p,hp,ne,eq⟩ := ayI ⟨e,he⟩
  have adj: adjacent g.val p.1 p.2= true:= by simp [adjacent,ne,eq,bg]
  have here:= QX hp ((ren p.1 p.2).symm.trans adj)
  simpa [eq] using here
end gX.Cover
end
section
namespace gX
def Lv (m u v q: Nat): Bool :=
  let e:= k5 q 0 1
  let f:= k5 q 0 2
  let g:= k5 q 1 2
  (decide (coord q 0< 3) != decide (coord q 1< 3)) &&
    m.testBit e && ((f == 15) || u.testBit f) && ((g == 15) || v.testBit g)
def FH (m u v t: Nat): Bool :=
  if t< 15 then m.testBit t
  else if t< 17 then true
  else if t< 32 then u.testBit (t-17)
  else t< 47 && v.testBit (t-32)
def djX (m: Nat) (d: Dual): List Nat :=
  (List.range 216).filter (fun q=> Lv m 32767 32767 q && bad d q)
def a66 (m: Nat) (d: Dual): Bool :=
  decide (budget d≤ 0) &&
    (let xs:= djX m d
     d.pairs.all (fun p=> FH m p.1 p.2 d.tag &&
       xs.all (fun q => !Lv m p.1 p.2 q)))
lemma elG {m: Nat} {d: Dual} (h: a66 m d= true) {u v: Nat}
    (hp: (u,v) ∈ d.pairs) :
    budget d≤ 0∧ FH m u v d.tag= true ∧
      ∀ q< 216,Lv m 32767 32767 q= true→ Lv m u v q= true →
      (if hit d.tag q then 1 else 0)≤ score d q:= by
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
  have hpair:= Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ha) (u,v) hp)
  refine ⟨of_decide_eq_true hb,hpair.1, ?_⟩
  intro q hq hbase hadm
  apply Int.not_lt.mp
  intro hbad
  have hmem: q ∈ djX m d:= List.mem_filter.mpr
    ⟨List.mem_range.mpr hq,Bool.and_eq_true_iff.mpr ⟨hbase,decide_eq_true hbad⟩⟩
  have he:= List.all_eq_true.mp hpair.2 q hmem
  simp [hadm] at he
def qL: List Dual:= [
  ⟨[0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0],6,[(7,665),(777,4145),(792,4145),(793,4144),(793,4145)]⟩,
  ⟨[0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],8,[(11,1108)]⟩,
  ⟨[0,0,1,1,0,0,0,0,0,0,-1,0,0,0,0,0,-1,0],8,[(11,1236)]⟩,
  ⟨[0,0,0,0,-1,0,0,-1,0,1,0,0,0,0,0,0,1,0],8,[(37,665)]⟩,
  ⟨[0,1,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1],8,[(39,665)]⟩,
  ⟨[-1,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,1,0],8,[(41,1104),(41,1234)]⟩,
  ⟨[0,0,0,1,0,-1,1,0,-1,0,0,0,0,0,0,0,0,0],8,[(41,1106),(41,1114)]⟩,
  ⟨[-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,1,0],8,[(41,1108)]⟩
]
lemma cgr: qL.all (a66 1880)= true:= by decide +kernel
def qM: List Dual:= [
  ⟨[0,0,0,1,0,0,1,0,-1,0,-1,0,0,0,0,0,0,0],8,[(41,1112),(41,1232),(41,1236)]⟩,
  ⟨[0,0,0,0,0,0,0,-1,-1,0,0,0,1,1,0,0,0,0],16,[(43,1104)]⟩,
  ⟨[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],33,[(43,1106),(43,1234)]⟩,
  ⟨[0,0,1,0,0,0,0,0,-1,0,0,0,0,1,0,0,-1,0],16,[(43,1108)]⟩,
  ⟨[0,1,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,-1],16,[(43,1112)]⟩,
  ⟨[0,0,0,0,0,0,0,0,-1,0,0,0,1,1,-1,0,0,0],33,[(43,1114)]⟩,
  ⟨[0,0,1,0,0,0,0,-1,0,0,0,0,0,0,1,0,-1,0],16,[(43,1232)]⟩,
  ⟨[0,1,0,0,0,0,0,-1,0,0,0,0,0,0,1,-1,0,0],16,[(43,1236)]⟩
]
lemma cgs: qM.all (a66 1880)= true:= by decide +kernel
def qN: List Dual:= [
  ⟨[0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],8,[(82,521),(4208,16905)]⟩,
  ⟨[0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,0],8,[(82,8712)]⟩,
  ⟨[0,0,0,0,0,-1,0,-1,0,1,0,0,0,1,0,0,0,0],10,[(82,8713)]⟩,
  ⟨[0,0,0,-1,1,0,0,0,-1,0,1,0,0,0,0,0,0,0],8,[(82,553)]⟩,
  ⟨[0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,1,0],8,[(82,8744)]⟩,
  ⟨[0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0],10,[(82,8745),(82,8968),(82,808),(82,9000),(82,776),(82,777),(82,8969)]⟩,
  ⟨[-1,0,0,0,-1,0,0,-1,0,1,0,0,0,1,0,0,0,1],10,[(82,780),(114,808)]⟩,
  ⟨[-1,1,0,0,0,0,0,0,0,0,0,0,0,1,-1,-1,0,1],10,[(82,812)]⟩
]
lemma cgt: qN.all (a66 1880)= true:= by decide +kernel
def qO: List Dual:= [
  ⟨[0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],8,[(114,553)]⟩,
  ⟨[-1,0,0,0,0,-1,0,-1,0,1,0,0,0,1,0,0,1,0],10,[(114,780),(114,776),(114,777)]⟩,
  ⟨[-1,1,0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,0,1],10,[(114,812)]⟩,
  ⟨[0,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],15,[(657,4101),(657,4133),(692,18465)]⟩,
  ⟨[1,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1],15,[(665,4101),(665,4133)]⟩,
  ⟨[0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0],6,[(776,8210),(780,8210),(792,8210)]⟩,
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0],4,[(776,24642),(776,24674),(812,16482)]⟩,
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0],46,[(776,16483),(780,16483)]⟩
]
lemma cgu: qO.all (a66 1880)= true:= by decide +kernel
def qP: List Dual:= [
  ⟨[0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],10,[(776,8306)]⟩,
  ⟨[0,-1,0,-1,0,0,-1,0,0,0,1,0,1,0,0,0,0,1],10,[(776,16498),(812,16498)]⟩,
  ⟨[0,-1,0,0,0,-1,0,0,0,0,0,0,1,0,0,1,0,0],10,[(776,8242)]⟩,
  ⟨[0,1,-1,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0],4,[(776,8259)]⟩,
  ⟨[0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0],10,[(776,8274),(776,16451),(776,16466),(776,24643),(780,8259),(812,16451),(812,16466),(908,8259),(908,16451),(908,24643)]⟩,
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],4,[(776,16450),(780,20578)]⟩,
  ⟨[0,1,-1,-1,0,0,0,0,0,0,1,-1,0,0,0,0,1,0],32,[(776,9265)]⟩,
  ⟨[0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],37,[(776,9264),(780,12338)]⟩
]
lemma cgv: qP.all (a66 1880)= true:= by decide +kernel
def qQ: List Dual:= [
  ⟨[0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,1,0,0,0],46,[(776,17488)]⟩,
  ⟨[1,0,0,1,1,-1,0,0,1,-1,0,0,0,-1,0,0,-1,0],37,[(776,17520)]⟩,
  ⟨[0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,1,0,0,0],37,[(776,9328)]⟩,
  ⟨[0,0,0,0,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0],33,[(776,12338),(792,12338)]⟩,
  ⟨[-1,0,0,0,-1,0,-1,0,0,0,0,1,0,1,0,1,1,-1],17,[(777,1105)]⟩,
  ⟨[0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,1,0,-1],17,[(777,1106),(777,4147),(777,4210),(777,5202)]⟩,
  ⟨[-1,0,1,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0],17,[(777,1136),(777,5201),(777,5232)]⟩,
  ⟨[0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],6,[(777,4144),(777,4146),(777,5168),(780,16434),(780,4146),(792,16434),(792,4144),(793,4146)]⟩
]
lemma cgw: qQ.all (a66 1880)= true:= by decide +kernel
def qU: List Dual:= [
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0],10,[(777,4177),(777,4208),(792,12336),(792,12337)]⟩,
  ⟨[0,0,0,0,-1,0,0,0,-1,1,0,0,0,0,0,1,1,-1],17,[(777,4178)]⟩,
  ⟨[0,0,0,0,0,0,0,-1,1,0,-1,1,0,-1,1,0,0,0],6,[(777,5169)]⟩,
  ⟨[0,0,1,1,1,-1,0,1,0,-1,0,0,-1,0,0,0,-1,0],17,[(777,5200)]⟩,
  ⟨[0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],10,[(780,24642),(780,24674),(908,24642)]⟩,
  ⟨[1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],4,[(780,16482),(780,8290),(780,16450),(812,16450),(908,16450)]⟩,
  ⟨[0,-1,0,0,0,-1,-1,0,0,0,1,0,1,0,0,1,0,0],10,[(780,8306),(780,16498),(780,8274)]⟩,
  ⟨[0,0,0,0,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0],10,[(780,8242)]⟩
]
lemma cgx: qU.all (a66 1880)= true:= by decide +kernel
def qV: List Dual:= [
  ⟨[1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],4,[(780,8258),(908,8288),(908,8290)]⟩,
  ⟨[0,-1,1,0,-1,0,-1,0,0,0,0,1,0,0,0,1,0,0],10,[(780,16451)]⟩,
  ⟨[0,-1,0,0,-1,0,-1,0,0,0,0,1,1,0,0,1,0,0],10,[(780,16466)]⟩,
  ⟨[0,-1,0,0,-1,0,0,0,-1,1,0,0,1,0,0,1,0,0],10,[(780,24643)]⟩,
  ⟨[0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],6,[(780,4115)]⟩,
  ⟨[0,0,0,0,0,0,-1,0,0,0,1,0,0,1,-1,0,0,0],6,[(780,12306)]⟩,
  ⟨[0,0,0,-2,0,0,0,0,-1,1,0,0,0,0,0,0,1,1],15,[(780,4147)]⟩,
  ⟨[0,0,0,0,-2,0,0,0,-2,2,0,0,0,0,0,2,1,-1],4,[(780,4178)]⟩
]
lemma cgy: qV.all (a66 1880)= true:= by decide +kernel
def qW: List Dual:= [
  ⟨[0,0,0,0,-1,0,0,0,-1,1,0,0,0,0,0,1,1,-1],46,[(780,20562)]⟩,
  ⟨[0,0,0,-1,0,0,-1,0,-1,1,1,0,0,1,-1,0,1,0],19,[(780,20594)]⟩,
  ⟨[0,0,0,0,1,-1,0,1,0,-1,0,0,0,0,0,0,0,0],10,[(792,8242)]⟩,
  ⟨[0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0],37,[(792,28720)]⟩,
  ⟨[0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0],6,[(792,20529)]⟩,
  ⟨[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,1,-1],17,[(793,4147)]⟩,
  ⟨[0,0,0,0,0,0,1,0,-1,1,0,-1,0,0,0,0,0,0],22,[(812,16483)]⟩,
  ⟨[0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],4,[(900,4161),(900,4163),(900,20547)]⟩
]
lemma cgz: qW.all (a66 1880)= true:= by decide +kernel
def qX: List Dual:= [
  ⟨[1,0,0,0,0,0,-2,0,0,0,1,1,0,-1,0,0,0,0],15,[(908,16483)]⟩,
  ⟨[0,0,-1,0,0,0,0,0,-1,1,0,0,1,0,0,0,0,0],10,[(908,16481)]⟩,
  ⟨[0,0,0,0,0,0,-1,0,0,0,0,1,0,-1,1,0,0,0],4,[(908,24674)]⟩,
  ⟨[0,0,0,0,-1,0,0,-1,0,1,0,0,0,0,0,1,0,0],4,[(908,4161)]⟩,
  ⟨[0,1,0,0,0,0,0,1,-1,0,0,0,-1,0,0,0,0,0],4,[(908,4163)]⟩,
  ⟨[0,0,0,0,-1,0,0,0,-1,1,0,0,0,0,0,1,1,-1],4,[(908,20547)]⟩,
  ⟨[0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0],32,[(4101,4753)]⟩,
  ⟨[0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],6,[(4144,17161)]⟩
]
lemma cgA: qX.all (a66 1880)= true:= by decide +kernel
def z5: List Dual:= [
  ⟨[0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0],18,[(4178,8713),(4178,8969)]⟩,
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0],10,[(4208,17161)]⟩,
  ⟨[-1,1,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,1,-1],17,[(4873,5201)]⟩,
  ⟨[0,1,-1,-1,1,0,0,0,0,0,1,-1,0,0,0,-1,1,0],22,[(4904,17489)]⟩
]
lemma bPW: z5.all (a66 1880)= true:= by decide +kernel
def axL: List Dual:= qL ++ qM ++ qN ++ qO ++ qP ++ qQ ++ qU ++ qV ++ qW ++ qX ++ z5
lemma eIA: axL.all (a66 1880)= true:= by
  simp only [axL,List.all_append,cgr,cgs,cgt,cgu,cgv,cgw,cgx,cgy,cgz,cgA,bPW,Bool.and_self]
end gX
end
section
namespace bF
def mJ (d: cP.Data) (S: Finset (Fin 3→ Fin 6)) (n: Nat): Bool :=
  if hi: n-1< d.pts.length then decide (cP.triple d ⟨n-1,hi⟩ ∈ S) else false
lemma w8 (d: cP.Data) (S: Finset (Fin 3→ Fin 6)) (i: Fin d.pts.length) :
    mJ d S (cP.base i)= true↔ cP.triple d i ∈ S:= by
  simp [mJ,cP.base,i.isLt] <;> exact ⟨of_decide_eq_true,decide_eq_true⟩
end bF
end
section
namespace P811Wave7Slices
def Checks {α: Type} (f: α→ Bool): List (List α)→ Prop
  | []=> True
  | a :: as=> a.all f= true∧ Checks f as
lemma joined {α: Type} (f: α→ Bool) (ls: List (List α)) :
    Checks f ls→ ls.flatten.all f= true:= by
  induction ls with
  | nil=> simp [Checks]
  | cons a as ih =>
    intro h
    change a.all f= true∧ Checks f as at h
    simp [List.all_append,h.1,ih h.2]
lemma fromSlices {α: Type} {f: α→ Bool} {l: List α} (ls: List (List α))
    (h: l= ls.flatten) (ok: Checks f ls): l.all f= true :=
  h ▸ joined f ls ok
end P811Wave7Slices
end
section
namespace gX.Cover
open dD
abbrev Eo:= (Col × Col) × (Col × Col) × (Col × Col)
def endpoints (p: Eo): List Col :=
  [p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2]
def triples: List Eo :=
  (sides.flatMap fun first=> sides.flatMap fun second =>
    sides.map fun third=> (first,second,third)).filter fun edges =>
      decide (endpoints edges).Nodup
end gX.Cover
end
section
def P8.ya : Nat := 0x3d017ee7149201ff005792afe72e9f01a5c052e048771c71c7180c9dc71c67edf447aca8b9dbd7f794b59de944a646b75b07d60497abbd1f4bb58e8d39ba1212b5cee34cdba4b8980e5faa8a5c0acec050fcd807df9b0bc9562011b856db8db682ff4af5807bef4b65cedebfbca5acef4a2532356b6c1f58125eaef47d2ed63a34e6e8484ad73b8d336e92e260397eaa29702b3b0143f400fbf40bc80c2e15b6e36daa827f0057b00f7de96cb60987017bf4bbd04bc011f9de977a007dfa00e8853f4805cf6d1f41b1e8e72ac9014fb4bda20009bc078eaa5cd38c6924b438ec4a6c3620437558b81a1d185e90065d951718081fa0e9082dae0fa069738a4968cab736a9b66c049745d4c0ce17771813b026ba20383c1c71c682ffc240197bd2d962f57ea140b58053c80938a48099d08aeed4039e014fd3a74042f8169fbe031745c23a51008ee0617e801f7e98e803e7255fde92df602cfb73b7ade508e944023b806dfaa5403a5dabbd19e8e884ab92abada3aaa2009cfd517fe169f028b80b9fa3e8c89f47d12e4c0c0e5b1a34013393fcfb002bd901edee196158fe4c02bec8039e02e7a74dc68ba74090725a01976803f48040f47a02fdce292403fe00af25608ee9f01a9c0e0ee38e38e30193b8e38cfdbe88f595177b51b420d3f4807be770003be000ebce0925ce68e39ddf6494e3124be8eb1c411020811dcab7dd20deca8b35bda8d82005f804bfe900f7cee00077c001d7900d739a38e777d92538c492fa3ac710d5020811dcab7dd20deca8b0337d537e153f07f7a4095768022709a4b5fd004f90124c2048099feba7c9c0fd74cfeeeca01cf00a7e36026f0097fd374023f3bca000b3e8201f7739a39ddc9391ba72468d096870e10472520a5800006785f3a02676cb08830dd10191d0d1e027787cdd1e2e3a019f74d971b01c3bfa5a42f11ea4807ddce7d1c00e46e9c80397c5a207ed401fe4003ffc0018fbd7f600dddb46601f798eeac1131c0207c2bd894d8602e7016bb2ce78ce01efa320173da02df007f8053c204fd67a9f80d246010fbde54ac6679594015f01a5ebbb00019f054038f4d2d1ce66dc73b8d4929c62496871d88cdb0d9d3341040467c294dc0beecc033e0c0fe3fd7f200cbd1b58ce8017f7b44752b199fad0097b4bd600ef0067c1500e3d3e4fa3986dc718592538c492d097c433694d9b665b04134074f85593b34747807fd16d261b611d3188cf093595a6f5b3a00cfbb5c01c7a214c7184c70081d2b6896026701e3cefbc017f4c04df6d246413a009f0097dd6c9eb6171f4768bacca02e8e623815a494e4a0694da3ac51a6fa125224d36e29e31cdc03182b4574257e274022dae196da48c8274038f75f1301c3e3175998c050840221bc33ac056dc8e9d3a601b7a64e29d4c6380630516be19ff0623c4387fd4916916d70cb6d246413a01c70323e3175998c05084028750193d32714ea631c031833ba774ddacb3673b7aad53e8e958028ffb80067ce8037f9734742ee8940cc705f7889842a02873009a3a671fe00bf0167ef5b422eb0b75b66c033f82005bef5b200033d934e34036ca63ba82cc70081f0af62336c3a201c72ee900e390da76ced00cfd512d18b2804beeb00b7b2b0a03872480e1fa8557eb745d3a6ce4c3923a74e9b512e9d3a7583506cc040eac274403f7603070213a043d2b58d8019f7b865f24a0277d80d5dbee2d69251300fba417c26de04ef0077924227e8095ca201a39a00cbb5a0427099fb3fea4019f2d96fa76d6506ef444d8067c848043f399ac53a74cd11c3bd0e392f36d7d1a1c75d6fb0df46871cca003c7506b833dc8109cc27a492027fc0832f013bc0c3f54cfb6019f2126020fa66b14e9d33407f76fb0df2a45c19ee4084e613d249013fe04197b4036fe6ac605df4a00c3e10024bb3d0333c0078f3bcf013bef5b466cdad88e9f5b66e9b16c9d017a00ff0067b6d38da07f5ae7347d1cefb24a718925a532fa619b4a74e99294bba404aeda76ced00cfd510383c7311c00e46e73928ece02dfdef40656cdad899f5b67cad596d5c028033da2678a07f528e73471c73a9a49306071a1ebe8e8be219c8d6df36d1d3e85d38b53d6fbd35a2015f00fbdd669a359ab4883e8085e3c121439cc470d124a7212d8d29b47d31d1a5368d1a166925b8201b716d6efeb422fce8045abdc32c12bf1cc4700391b6f9c8c492da27380b7f6a00ff2002138063ef5fd803776d19807de63bab044c70081f0af62536180b9c05aecb39e338065ed689006f8141d804fc05af82cf428420131006de9a03a7ea6722e0237009fda4c36c69188ccb49b6bca5e803fc019f7691402ff47ea51ce66dc6afb246d22496570da258099c078f3d070137f04986c02c765a4d66b7aca00cffa06278e62388a490044ecccdcdaa6e980a0c3e004df27953a754365a1001ff520003bc0bee025f249259f46cdd3ac33930e33a74e98eac6dd1fae013f9203076cb41b9d69000e9d8161c9249e6dc6dbe6fa3ac0572474e9d36a6cfd5c036ef0013fb65a0d82adc92493cdbe6dc8eb015c91d3a74e83ee5806bf4e9d00cbfee028037d100f7c17df8b3eefc23a51008ee061772007dfa63a00f9c9a163ba013fe03003fc80056f5000c7debbb434f2b68cdd124b9cd1f4ee69524a718925a53c762336c3a24f280b5f0ce78cf6a013fb5a37ada33673b7b4e05efde8e0002fcb2f9b630c021e4175af937759a1b72710deea91ce6db466cd99cda347d246df36d9be73b139b6c39d1a168d4e8924ddaa1b740065c54af8b4320f68036e05a78101e39bddd10195fee108df53acb7a470033ef401bf8dcea501b3e5e8e700f7c043e02370a884aa3aaa8d26cdfd6d0baa6d1d536bada3aa6cd97402370baabbdd199e01b76f89e6d9bc17b4e05e804bc017e5a4da876aaf105dfb06de0b375b6e4e44d0ce9cdb69dddd4db342ea33e6db37ce39cd38e1c9ddddc5a9d3a80575b6c046ed0546ec9a948f89ec8c0beec7604078e6e47013b815dc040f8a03a73f8fdab7003bdbba1a4febd4050e02076202539ef53ee78e806ddb0ed7845fcfc4f4031797cad8053c07fe900e9c03ee142058226852850d304e9afae8602e715a48407878101e39c2dd199e01b76dc0bd601cf036fdd01e3f0ef5d9cdb4b01de4bd88e14bc355702738169e04d12e04f7ea037744c040f8bcd5e7473e023be38ff9f53acb7aab007fdec06e76f4013f01b3601d1ce01a79e010f808de8051095475551a4d9bfada1754da3aa6d75b4754d9b68e8f6ed00eaaef74667806ddb020bc1d0567938a49a20fdfd200af81cab0006bc9644807ddce7d1c4524a70076f8a4125ad6d007f01a319d20a3ae9c362d00c7deb00dbc3959a74e8974e7347d1ce68da494e3124b425f61b66d29d3a74e99e80b5db3bc74ad4027f6b46f5b46753a414417bd3e965b5368063ef5803bc019f0089a744ba7399b71c73b0d24a718925a12f956cda53a74e99e54aa0703bbb300cf81fbd07ff0001fe013fb5a3019b674da23aec66d1c359dac32b4deb00778033e1d69f274e61b71c72892538c492d097c433694e9d1601c7204b9c39d98067c181e7fdfe40277
end
section
def P8.yc : Nat := 0xf53f8bb6a575804bc80181238e3e8e7773472371b6f9c8dbec36e2afa5391b7ccce6df32e4386dba381a74e8036f47a451b2df1420273f53023567bc7cd99721ef369966e9949bae6cdb3e8713dc31a7807271bc381c9c21ad3c700dcef95c414be2edad16686d00562875506c01de017ffbc43aa625aaebb9f3533d7f086a84ebdb7208065a2e8b535a4a3a970017f64002bd2c2d1a3a25f37cdbe719ef7467a1c7198eea74e38fa78135467df7a009f00f7b48743704968c88c75b643902d34d03bb9b80c0cdc94e25433e4ab9994f95c11dc51c51bb55c7a4f3dcd32d1091bb601c78030700cf803bc938268905d3ab47146ed5131b1f4933c17b5f1ee82b589c01976c01fe488eb0c052f57680533469ea39005fd1644841794090e4b2249011bbe00fbb665b50d5d807fef89d3aafaab0077de8027eeb006f93dc5d62bbb696432803be99ee270cfa3ee62e8ba7311d77346d2465a0393a01d7e0b56a001be134ad24a51911c44d90e00bdc0bcf40484499d0b809fe5a40009f644d7d5401ff690f807af3f870107c81d355f480067cbd004fdd600df27b8bac74e8f9c62e8ba7311d77346cdc94e25433255d894cadd00e3d5da70aea8ce7a6e4017f44268fd4ffc03bc235bd3b11c015bb6c39206d2c4dd541b3d010bf5a0684b435d88e2a143eb7d89d0980121c036ed535fbb5a5ad698124f524908908223ed5757f13c5ae9d3a4ae8273ad230006f84c050ed7f0c1e8c08acd32deb0067c191f0840202739527e80edfc0096e05176c64363016baf65e1eb66e99688229c090fcd25808ddac058fc0217eee4b8bc7fefa28210e7f9240e6f77530205776c644eee0e772306e0ed760807e4207dee18047e00033ed00ffced3aa1baa6a1b0067ab00042ed09b4df33365a3366bb9a38ccd9625b68cd0c8dbec4e6df3658165da95aad35e3f7f24ce39e0089d804fe14b5c0e9d2b19ba286cd558401df3a00df4bc5d07619bdd12571d1a63a25655c74eec4e6df374db803d700cbb52b55a41bc9e040aee3a277f81008a70085fbb92e2f1fb9e116b7a01968870405afc0217eee4b8bc7fefa2821237814ac22a88968029ea805bc0b0e47449a474c744acfd67a75100d4ce4ce64e0ae76c64363016b88e1c1a4fc13011b80e5ffe39828114e0487e69058f65627b8bac74e8f9cfad331cae38cc704ae3abb129a5506c0db98259d803bc029ec202ec046ee7a7f6447483556540b6168027c015f818037c9ee271d3a3e73eb4cc72b8e331c12b8eaec4a6c39f4038f5769c2ba8c09a209a9b0e7d00e3d5da70ae6d19cf93e8b223a004d991d9ee271cdf47ce7d4798219f46cdb4b58a00fb8071ccf01fa804bec8b2240d2ed2d8124925a4c3902f366e9c943570107db70053e080f241d4e588cf1be00df4af4013e00afc0c01bf5fc4d117eaac5a410800cc84c7500db92112676ae012fdd64591aa2e0e50075289a3e16c0b490c2b0b870e7261c8c5bce4c3902b3ee66da2c3680006dc908933c7fb2f2c00a5c857701e42104f70da758a70a2a756288a939578dba9004fe02ff6eaa0d9aa4066f68493d3b11c54285dec4e84c283af7403bf65e58014b90aee0e50077925ad274c806a739bfc8309eb88b4908b671cf0044ec027f6968408079d89c03d79d89d09a17bdd00efda5736f01a914e9d50dd541b35325e80bdea2222914624f4ec473a806dfb13a1fe7efdcd3a13411b2b4e99a60197669b536374d9ba6b56721323febfd2c848027f2048f027fb49242c70042e0307240d8e484e9d3a7399774d809be087724b5fd27f31b92539289289f7b9a7424f5a36d334e9c30cd368a374d9ba6b5c709058e88027f089fd629dd0113b755086aae0b50117e292e2334c974e9f471ba38e7623803f905ff3a8acd0067bb58148b68c674d4099e032fa0f6807a3d0009f0067d13cdfb695ce60353d4e9d50dd5421aab2f480039e95104be34e313dcfa38e3e8e77623fc04a21fa333f90761025838191f6c8044e018f023fc44a7d10a020522c298e01f702dbb0693e29d3a74e9e84a4e4b9c924980065e9d231ff92b25e8b34040a45481484a048774d064e00bf68037ed60522fbe86bfdd628053c075e5a7e8121dd3e57c4cff1ff428033d804fe18c7019793d41ddd409cf8ac896941178079847e05ef8899f3d010bda346bb4e9d100d79a8037e1013ff2525d38964e011cc470dd72402846b42900ac53a74e9d4272d3a83a60e7052bb11811ca3813dcb4fdfc5909581eadc32ce167f01bfb701dae5a424297e701b5e3039f804fda051c025e3b1082431ec027f74fa301ef8133ca449312203e7805d40ccfd550de023f057b96c7d18ec681c7656805fd904098e04cf0a492d38007a0138797c0e4e04872009f0077a0733211607b73d4e28121c060e112496449fcbef4013e7b81804fe176700e38077f0480bde0d0b18b6336311cab2ad1bbebe62d8fa3a0b1d07772227df7656805fd907f2e7008e6238e75d7250c89a13eb7d0d4e706d3a74e9d5da98a6e34cc63060e7052bb11811ca380a5da58c16491292423913227c3ae38e3417b802fda00dfb5817f8140ac17ac453a744019f41a8037d50127f763a36dd174e52347f37004f8067c027f034fba67a4930209d774c80bdd9462784c3c21d024b8105c8047e76864042f20179292557dc02172d5d8b03ef7a2600bfd376b6923e6dff280a1c0b2ea80a5e9fd812fe9ec8058feb468d19568c032f4e160183c81f7bed79969b801bf6b019b76b0a081754052f4fe9654ba685083fa496baa0a75067aabf9bb8f739ce73475dcd1c924a7246b5a25dd89d19549ad1b69b69c2a3c3372121684e10e3e7792890040ec890fa2069f74c038e498104ebba6405eeca31fc245e1fc8019288120424b38f892e9ce68ebb9a3692538cd6b4bbd894d8741cda6da70aec33e81c79c7cef25120081d9121f45b1ccd4d5a2afeaa660c1d12789a8e90520071c9ae0afa41aab2f481ddbda12f1e1b0e0eb665bea1ab8083ff7ad4d407ee017fbd004f802bf0003bc9ee744be6fa3e719e998e571c66382571d5d88d9b0e05cda6da70ae6d19f4279ff45b1d6a6aff8dd3a7449021bb426ce5dfe8549a8ba2d4d40ade9002bf0003bc92e897cdf47ce33d331cae38cc704ae3abb11b361c0b9b4db4cb6b9b467d084ef7e880adc11fffc1c00e400e4bb3b0df4240b4ed09a70c7862c0844c1802f1b752009fe015d3aa1b4e8c556c04de010f6a521b47b9ceee8e6238e76239246e739192e8974af61befe69d392124014e9d300cbb4269c31e0060709818f40013fb6169d3a0217c601cf09d17c8005ea140a03e700cbd3a74e831f69c5209d80402176a521b41249e9d8ff2f61b674e9c88a0ed3a74c04ae730780181c26063d0004ff00a4d0cf462ab63b80039f401d16c5bbed737471c68e777347248db7ce46d996dc7866dbe57b0df37f821487aba49c526754ed808dd804be0297082b92492e9d3a00d0d4f77f03d44cd3121805fd806fe803a2d8b77dac7471c68e777346d236df39cd996dc7866dbe5fc
end
section
def P8.ye : Nat := 0x6f4d3347ad9905136791f200ef02c3f4037fc2004e70513cf23f20c03324d19b6a6cf07b08342804032325fc07000b815afec18efa2d9503c003ff080047c021e5888175e9934c934f94fdbf400fd61886be583403820ba0d9e08da41f50988040e4924d3a502de43928b8a019f00bfb02779260fc07500453fbf70c02bf3a00efbde51d4a9f1125d12dc72804046766dfad2a602376cedfc8de0e902bf2fd003c7089a000197006fc06268cc924b9cd1d7734a92538916b4a78ec4a6c302e3b4673f08a4939ca52fd810bd80c5e3988e2291b9ce4005781a3ea830e013f8053c013eff30bc3ecdd3a00cad4f5dd96076766c1b0f4c938a4cea9e0089d804fe4009dc089f784e863b4208f2f0f84c3c11aed09adea42033bd1627f97c20297082bc83aa16fcdf00df805bea074f2d06eb0cdc1c48b4b26d0eb144d04a43d8c0731844ae09b72d3d8944a4c250d668d020eec2c6da4e990ae48b06d43836941b0183b463180cae280908b0852f01bbd24b811f37f04a3f13593469d681fcf703050a832ef4bbd004ce49c569fe3c280a2145f052be28121c060ec481cfe625507e5e8da8e9d005ff4bbc97a058f115bc97a2aa8101f8ba50110991ffdc013e011f35c0ed68f207c7b01dfb05fc1e77786ebc715aa9a2155b9017122c007ae20ec6200067f29c3b083260486dfde8cd1a720065d954063aaf9834027ec043f01b4991e3348b82100a1080181faa063484c00f88cfd3e6008d7ea4281de82e22b9d76eeb6d071f7601ef03a7b5b23f43e9004484074c15284ff00dbb3c1f50287582ec0ef638177c051fd5934b60997cc88c11090380648658ca302dba00be046802fda6c0b1e0eaf70fe1ec4700057a20a02f7c4d215b58a19ac09748380aeecdb801b74f89e5ef13027745ea94287258050481f617aa9539c02c76c611fc1e17423018dc90210917d0c020705f392038766dc00dba33bc245807a6c83cfc2009e4866189a60041f1439d5c9021399dc05a1200e06b871725bd60c9a6085c6851a1c4584677848bc102cf07ec5c0063f0b0004a0d58600cbe1a14206820a2e6002bc0a6c908a03c217e1b0f9c13578679f01f7ce0703a123c854d54e6130772d24c010aed249268449f40f722ba80fbc4006dc8840060fd2eb0884c8ffaf0013f02361ae076b47304e45c4f1a1ec0a05c72c46224212b300dfe691b71d33349af0ee8096661dc4b8c5548aadb7f7a368e4694e420195f282859add4c319902190bdc2ea0002fdb0077b0107c5425e1e6c0b1e0ebf87f0f623ea6d16f69ce55b130949c5cfeac314190109863106b0019b8101d1341cfad43226862391a1494d890ba0c47005fc08d21dade996b817a169cee130e8e803eed8032ed628e1a8c38065f0cdb9835309f1224a8eb9bd88e4685200d38a190f0c916d9cc3337227c97b8d3eb86366f4e75da74f060a28ba382009608a47d201e065f0177859cab5934084e5940058e8257801ffc0ed553e433a93d3a74d9a1c17d0e21001039249eb0e4d6891401c6cc3c015f2140e0da07aa98323c962018392555fe132742fbea7cc43557f908c3b02ab701a3c4a0089e343d816004a72c46c54664161a648065f20bd944b8c5520383921c9dc6335bc7d338a5d00f543c035c37c00bf161b8264e0ed9b655b1c13b80683a22e36c5a9cb113efc3bbff7a74017fd1554080fc5d280884c8ffaf0013e011f359f47bd19a694e42019e29d3a74f92bc636e3a6d2a0aadc068f12802278d0f6058017e2aa073dc4b8c553cc2c20f0f27718cd6ea7d33870b142ed9b655b1c13b80021edf17500d70df002e11f943c3981c53f97de8027c031ec027fea38205e803eeda8fbc475840060fd2eb088481b7005fc08d86b3b6aca8be40617027e539080678a74e9d32d8339a46dcc34a98152380d1e250050f0f60502e3932bb87e2ef079dcd2312db39866938d0fb89ee34dc62cc799666dbfbd1bb85ce1f368b7ae76f5b7cab6a78303c18286dc2ea01ae1b007758e0a1dd1423ec331b699a74cfd750b6cdc84c36831f78140c4e75c780185da3354a96166da3a25b336ce326ef467a1c74698e8e8b8caae3e57b11c6d997210fe09087d16b7ad443a241974bc34cbe14001ebb5b88a85a23b209039e94e90e08e8aa04cf49d014bdc7dc0277e01c39a1c683ca748bb6b469a18358e9e0d872775158482c603d7319b888c2b6284580b1eab20059f7797eba58780ddf4935a9a815bdd00abc0258ce3ee013bf009fc5ae0f78cf9708e12073c02de908e81f009bc0258ce3e374b6bb119252a19b0e57625562a8043859286ae020fba09803bc0c1e5a4934c80d5c047f45f7d516a6a02977413723b13a537402f734ce299e438083ec8b26818dcb4924924924b498723379c8dd3fe2c8aed0eba679300a7807fc28c61411cc4739cc47248dce725d722bc89cd1c923739c8c79c8cd24a7273988e37232e4015b9a66809634126750e020f9fc000c0139d01fe02d7914169d0065c01dee803fe1462cd8ce9d17d1ce7a0442840b8109cb2ade8d0c1839e7e125f040b8211e0c9a6085df80db594854c82d1260ca3804bf007fc7234969fa480c5feb6e0add941570e6f80189a5b7ce0703a0d1db6b290a9b68a0375b116458fcf1c8d249268901e3842fc361f3826af0c41ad9f013bc41478027dbb565005fb5130013f7b1a00bbc00071b40414da16ddb6b2d32a6142f6044fa0075e06478739ce62f3b61ca1b01afc23723731636a911f424bdc48805c947254723425f474e9b1203876010383afcfa0e1a6fc568028ff06c058087b0107d120df87c2deb5918aa6d9b4a5de6f11b6db8463e92cd38c02374a7def4a441a8aa009fbd9ce7006ffc1c70edf53a66a5544860b7c4902ebb48379c9622c9b6e36e2317c223ec28183c05be793601bbade6df37f823c2eb01201bbb0e6d274fecc47126dc6d8065fa60f3788db6dc2204b5c4400ff9f025adbf0458bd4a8cdb88a9b6e36e2317c223fc836118211357d4322628226aea3127150704511b368b7a67d6f89200cfbd6c2c64f901b5faa33bc245e0607010b8121dadeb064d300273a03fc05af6457b618dfe6110307004ee7fcf811a00bf6a3cd8013f8080bbc0a1edb18c49a1950a1ca013fe5c6dc462f848bc102f74f26f946eec1c6c2b451c49b71b60197e983cde1b6db6fe6dd618938c32bc3bc979b7f5a8644f92f62391a14a1fb4e9d1260ea619b71116fe1c06bdd8083e049802e9c901e3ab7bd22cfe6cda2dec68936f89200cfbd6fdc0043f8e6ccb90f79b4cd3a7c9d753a7d0e27b95a4fcd14700dce1388197e5bb6b47a80fc3a600cfc48c744bea74e3e24be8e38d1ceee68da46e739cd99723e6694e57623fc3bfb2b6da202b3920e47258a7bbfa8e7b011bb0097d956d4d69d0169d57d2090fcdc9872006f9c66f804714dce0e776b4060f08142b38033eee2047fa9e7c077f5fc5d04c01de05df6f99a49fac80d5d26f8029e5567102784d2d6b4e2c3a9816197fc
end
section
def P8.yf : Nat := 0x18002cb179facaa69f1404ae023700cbf284e9f2b40d3c004fa51596c2a924d43e872ec8d940928a400e7daea180a10aa1206b029bb58631c13df20221dc418f805fe9bb5e2b06a0dac191e4b100c1c9293af09b78171d924224045e035f4452602578125075e110fc400d42840ae9f20a13f4a0bfc90410c894294c05dc0e8887c06c8f25892f9e1130f760f7e94015f6b0259ae43d60574f943d6f95d0f0a7879d43956596679565532ee9d32e5761706bc928a400c7d5c53a642b8092f7122017258400a06280fe6f7013fda061f0a108050840052c85c129e053f87fff013b9b7563a040a7e035a1c95c206c47c47771024f90045f74c18eaa0e79bf5f280357683df00cf4467a0f3637105b1b88552bbe507f4b19484f9c5ceee3cdc8db7ce42ab13191dcabe8d0b16c91d36a19f6012fb2b02dfa36dc078f6e55b9aca928c5e0f67404df0e28b2216ee3ddce3f0ec5563b8251c0a8f0fe1f3ada84bf3322c9063bd20f730e067e0005640bba1c22774c052ed9e4e98105cfdbf3b1b364561b54fbba7ca162df07ea1d86c1883a174630a4646c390a51b66e9c860eaece0f341eb0f0918d129dcc30b4392d2459601c13a5a7405fff70f325d3102c6260532361c81636cdd3902753ff7005f8033eeb0097d9c678ec17acefe708703938cf5e0fe8500e2ed094f76d600033fdcdee4991653a04ef74c038ed8fe5678f698db10b7a266a08eb02edbc3f806148f38e3473bb9a3691b6f9ce6cdd36e3e91a58401b374da86ae020fb8db5c1292a5269b0ab00bfb00dfa509745b336fb989a6fafcd040e4209282b441a201d804fe5ad00afe005dbb6c39115334395f17443e6fd1c67ef721627fa53047fc0e9a5692442041014392e1c542bb4c92e8f43aeb2e3009f90014f015d22b005f4c040e959a21187e1e8f816e2c193200dbb8e38e38c070ee33f7b96c3a00b4b4c90d248e24104104252082392f338aa522906ea0f8a669ad2467c5a5a2fd73e63b46ab807be8b2f48db8803fc80e9fa08681c36d9a5387b38b2bd5f8760458187ba2d910c383e8fc2d3227aa862a2058ae872372c80a5dadfb9f4103ffc68dff070960cb9e0111d888eb2acab46836335b430e888c05ce07c723acab2ad1a0d8cd6d0c03c7654e9b4014bb34dfabf86d1089f81f86fe1c21e0cb703b3c7e04f03831f81ec8a355075f0977815de0c5083208074e05c77ff7d04078e07678fc0f644922306abe894162f250d0542017380cdda23d836f70273b0afd936881ffc0aae175862c20ffcc0a0e7710cda0d9212492d26630ad18cd11d24c94123b45e70255507e87415bdc7b999d385470fa0010184af81b46067c3b82406478629200fe7b4528af30feeb76a8a45ac02cb09178027c0a8e015f034f809bc0d58d7e2c502430d285b4d3cab386678821f276e003ab812fe05a60d30044e13588e18e5d35ee3108b06aafb929d86f8e1c85adc8e9a6428d26c282f84129b11409eed064f43ba45ac02cb6e6f1002bc30897e03f78427006e2f5013b90480f1cd94e5801b5bebe01f864217a43cd0208987773aee6625d3b9a38792b556e4a761be387216b723a6bb027516994050eae249dc184811df03e8020ae07c5376b8dc4771000940e21562992614178042e26cf04a7b700c4e03e76dfdd312141cfd547e010f7c14a26015790022f01d6826daeada7960dad1bd16b20a29a80cbc01de013fa0187c21f4925ad20807a64d32da67ec27c9f02ff29c36151a93a31b39185c06c01ff80065e02276c027f3dac46aa492d690353f2ac53b072126ececc19af58a649c526754f0b8ff41d409eed064f1aee916b01316507f784e036baa028724e0ce5f22e3c8ea758a8dd885b1bb1083b3c228e00ef004f8131d520a42c02f29d86f8e1c85adc8e813a5b73470c519c55bb032b5ae02e920067c026eceb5328071e9bb0d9a2e630e4ee3dce9c4ba7f0da078ae13bbf005439c4df9320a05805f76832706f60ec008363e9d3358a3c40a10369900209c31cab34590ab28360b7f0225e80077a2d00f47a0f689e6fd9c55bb032b319a09d2438095eb153a1f9d6daee9261268bdee01a7806dda03df24f6312625cdb892b00a10800abbb01c947883bb6d638c701c0257ac50a34a04a85d6c2106e2ae94092a78037ccf11dc037f00dbb407be4846c2060e081d2b4814278043e20ee96b1102ab8106789dc037f00dbe2a8053e9699212b2ac6255c92b06cc2de8e623803d76fb0df50f5c055f6e01e7f90127c2eb0c580081c061f4137f11fe16d070157dd3a74cb5a7eb1368d5f016f8700103a5690284f06df81d9e13abc2cde0cf782249d2ddc0ca00df3012b8081f04fcca042ac1f2ac6255c92b06e42d8420dc57270360b5f41e23bb880bbd9355008fdb7c9699e442e8e7c4144f8ff6f301a3b6d80c5e703b1db6c24be12ef02bb8169e0cc5080f703218c032edb7c95a408b5c162fc9590403a701db84023784eaf0b37833de089274b7f87521e0dc85b0841b8ac50f12303806fc0bb8196d60165f11ddc405dec9aa8047edbe4b4cf36f9bccab1897249ca62ed43500407673414c4eee68d5e4a94666e6f61b230e4453ab14e9b374cd62b9ceb7148780806bea98033e63e859a2c89727c3633912b5c0cd6a40d2a25226d4c5a788221e7058bf3a1a80203abb389bf264140b00beed064e96d497a52a81039a35792b6cd199b9bd86c8d900019f672256b819ad481a50067c0201afaa600cf98fa1668be6df4ee624ba71f98ae723a62d3c4110f3830dda80203abb1c3b8e75d90502c02fbb420bddc0cb6bf9cee6269ba73b15dcd1b49ccf366d9a33373e72bb0db36c39114eac53a6cdd335f8b7c0ddf443fb38db5c1273b5204ae9b2c08c95802bea98033e63e85d3a2f9b71f9b028cf4cc72b8e331c12b8eaec46cd8702e6d36d32dae6d19f4213bdfa24b40d7fd04d478001de49744b964506c805dfa0c780b7e066faaafe8b5350307809f15824060e6758e0237009fd90ea5030bf467a1eb68f0e404ff8e62388a4939fc4e9cfe1c041f016790802bf12815fc0aced86c89a533da21fc056e04976d9834fca749484015f800ffa0225f20bd75b7c82b6fa0db8ab4a6d74b66db364bc01973fcc72b822638040f857b129b0f89a5a4b556d19cf93e884dde9d3a0217c0b5367bfc46c0bc7a6da64dd64b0a8eca9e03b2ed605cf200057e0007792492cdf47ce714fcd463a7478e802778d0dfe01afb5a200bf9d3806de012f00879002afe8d95a64ffc5e0aed0000cbcac1ee31467b74810cedc50b9ffd08afa204238065c064ec032ffc00dfc181d3aa225093af88681401be5a13ca9a49e4bc97b9d3e7205ae495e6f2fc020b85476529c9daf8056e15b8b064c8042ee38e301c3b8cfefe0207a35001befc7887233820037e9f47403ef21402ff2ae85940287a209131a8008f802bda8804fc
end
section
def P8.y27 : Nat := 0x28321cf8153c2b6d25bd4074f3b14029714abb3076bf7777127b8f77de4e8b5d17f6fe1d603dc90077ecac1a031f622707074afd5089fa40447660d07822ee495ea0e4ea0e993f1bcb05794bdfd1baae6850da3aff64319d11a2f045ce351cc052edd726e993f1be761984888012d420b87dcea5c0028fa018bf46eab9f3fb1cc7400dbb62e9cd014b891dd2d0d9b0e0edf8803ef01a78311c92496c15bf0a65605720eb01f583203e40677c156d007487e05eb880d868cf059568d6558060ed82de012f00d7c20de8c0c14f2f2601150fc219ecab7405d3b2acf0ddcab155a33c358bf61d6020f9025fbc04c3e7bce036fb719c1c5f72af9f8a22707d3806aecc50ede80467028bd0019755f384772ac5a02d91fc1e3986fb8967261c8c4b526627ad8db09f384772ac557d43e2129a1956a19ac3ef00779010fdab2e0838ce0517a010414d4d5b0544011f02f7c730df712ce4c3918c126626a8e1a700d5d98a1dbd00fe0261f414f8573c0a2f40089c92c892d647fb140e9e05478420142905f7c01976fe3c68f05446fc4a10119f4d0748a140f0177c4a100f4ec4716701e519b687abf1f8932b8069f65a19208978a82af482d102f3814dc05aed81835ad30696b44e2486b66166b9ec04b3020e0e183a103fee22416f5b645b40bae49010bc7007aec058ede013bc1a4033c92701cb74c8bbdc83a8325ac892480c1c84c0bf4aca0537016bb60137886f741bdcde603a687ac78299181da2ede43f8417c41b7e8065cd33f7159192b81c9ee80edca0bfe7515a920057b35bd6d916d450173f2505ff3a8a00ff780015f6b7ae91740647f816bec68701e3e80a57811fc103e6bf181c3b39d1d8add3192381c9ea644066764dfaea0e89a77529cdd36e255b708ab8121c100ecac026339aac020767e39c07daca969832acab2a5ad19562ab19bd94037eda889c91f0fad386019778690af975a198b8febc7aff1130e018f6587a081881306bc015e013fbc36aa8000cf292265c996800a7a22905e586c70f924e0710ff85f21e0fcf08132e02f7678c56754d56697561a31a7ca612e83a2eb794210a18b9a284281f085f0ca00321b4924afa1c04ff6a280b9c20bd813cc5f43d6f2840d88f2248a040f24227abea18112c82300753f017fb21d03333861e28e1d2278690af95007de8e02ee301c3f31f33a23bc2d10a4b815bda4925afc34527e1b554000679026bf4ed000dfc525243afbcb0d8ca7f4f61c188c881d83ec300076da2ef70573a1c3fee064013e16f6322f0304b1dd3a74e9dc272871af016bb2ebc3bc3adee6f105c3a0c0cde5125c55b624924056e49555abb46a1d605e9f0247968f022e79d0307e89fc0207803a7815b885cffb8306742dec645cae58d5037d0b537016bce00cbf5e015fc089774ec71138f69b6470bbac1de2ff5019bca24b8ab6c49269b2274eb04d0ad5da350eb0358a281e1e0216607a000037c066e490a0492da7470496fd602176f9b6cdb892a53bb6dd8083f2beb2b1fe2ed8704d7807fe1a64fd6d0a44984271ce038f949b194d15c227012286248284e39c056e514d210b6a89011b825dd182928709dcbb6c8b08bbbe5613d024fc00a774491c4174e4b2386fc1d975e016bb792f62b63a974387cea2e065d4e85bd28b6dc0430218369e0baa74592895abbf6a04aa52aba632400e687aca8b7cac2932a60071e008fe0053c032eea89625d05e9cde4c41ef0e100f2301ebf30163c8af301d3b6c6d6f0074f10e8e961617761ba8c496e4a78ee7cdd3a387447d6cd3a67eb66ce3ab0a9c755d2f538121df9e7b26578743e5613d2012f005f804bc04006fb750ed48eb0ddc5d6261c8e3847f9011b92d644901e3909817e9596808178249c092e013f00e796b681268109c25ff837da03b74ba335c1636f10149c926052cefdd26404ff204bf78aa2bc2b1e0a67f88641d011384060b803d15e95abb012496960afcbc01b7c04aeda4cb8037e064f8c167e04e701838135e78df025fbc57e028a228600c6fd0038c6049344f7602dfce8183e892492482e9cbc18b170097c207fe1c27c021ecd6f5b66cb02c3d0365c92499e73b240700be87b125686229a848036e490143d0b06787509914e0e987c318012bf2c25463a744fc3d99437c02c765128ba03f5008fa2e007ae9518e9dc43734008f9abe1798fcdd04102ee1618233d8880f1e88ff3286f956c1104c894163b21806dcd6f63365d00e1cf520c0724060e899b09dcbb6c8b01d3ff86e824007fb9d008fa2e12ea952a31d3b886e687b123d6229a848036e4d359e3bf82204a700e3a2c7c243e099720ae70a0d25075f111bd6d9b2cc499be55b00e3c7f9278d9eb26a0b1d90c036f305ec66cb084fba8c124e0307ba142109d00a7c210ff8f01a9a045320036f58a60197a0f685779c06203f473886e66c83cc9c3b92183dc4a1867a4a2082fe1d3c6c068e8387643e2e2d972a99cede9e327b867a88645629cebbccd9070d910ae7c9914fab3ba0197549eaa55def1b01bf298233c078e03c7a23fc208f286cab64560005fc66c038f001fee74023e8b8ec3f038314163b0067f0053d9ad1c0502ffbc0117f006f701e38141faab87d1f0f02186dc0981027681b1c6c2f411b0173b46c068e8387691e5e2d960a5724f525a0217158b83efc84baa521abce37baef104e1b21f2e91b0ad914d806dde198047c029fd4d90e04fc870fce0046ed24203c3b49622fc8f62856cab64560005fca601c7800ff73b75bfc
end
section
def P8.y2f : Nat := 0x2ba18f36cdf00f9db94487a1231431cfb615fd6c0de9a5ec8b6c2b5b03c3f37b89e74df602e4b75f00e1dea0d984021607c104a22f815015fd01e9e00c67805084f93e062f03c39eb7c0217620a836edaf7370f11180b5e3e8feb60d260812a6e0603fb901a3f7703002d78c88c05af1f47f5ac894147c27222f6336584a9c924924069e8bd70a12bffc953474c85470f85095f81e8856c1dd3a74c528432878437c155f1658e8b3429507a52088a0e5ac10021bff7c27222f633658427d52900e1c0c2e4058ed2d8125ac10645ba642a387c284afc049f3a057720347eee4401978c88c05af1f47f5b06f2000ab04c7c200c176cdd3a44a6c85aeaa7970173b00c9da46d58da50040f1b91b4a00b9e20b3c01bee5d87acfc23f0e66c01926010305ea80185bad14e80b7eec29931558e3eaa436dbeb25f05e8c7793a759f8f061cff0207fc3ab823c7c9300e7c94b9aad2aa1d3e4d3dc002efea95b1c66b0e86d3016bf7d601b707e01839036bf59e6ff9a44267c9fd63a0647e23a334dc5b1e9ee4b75f05ee1da0dfe3450b256dbfb9c87d82090077c921c6d57f60c0d4fd788a047b0fd138139fa8488aa1ed810f0c380053787818337e8eff096b9ea025f05847b368d24d740e6f3b1403d79d89d09a17bdd00efc84033f65a8310f6e40787d2e1ed2d08100f3b1403d79d89d09a17cc20e0ba6d9b6a09b24a7316c002221c6f4300e7e0d08dfd19dedaba00bf00578165c9249e8e61be01f3b7360f21792f36cdc0818803577c03b2a2816064084c5d834215f7add1d668950efc02f77c9c090dd11b804ab078f0ea1636f362c36f76167bd672ce01b700efc04ce138f684d9e77df27f414fe0aa08503c30b46b44a1a7261b72130212e3540f5780f5c9e924a53408070613b493fffe2c13ee48391c04ced18926772edb22c2a7f54f82c0354500fc2420eb2d3e06ff06ebb5f278095eac594964482e9cf5812ab44a13b97748b60af7e02b41d6042834c0114ebf6fc005fe04bf249834a11b2c3e1bc08872addc5419fc59644033f780467c28f5bb4757761f43a3d1c05df00e38407c907e578669042810fd2f4080314058e01df00c790133b58040e0447eb3dbf8167eaa7f600b7809bd8047ee819ff8281bb48099d95601038111facf6fedd12005bc04deda719342d1804cecab1fa7c038e02078473dba182b2809bdb0223f50103b42b50067f189c392d210e7463fddba137f80217028b80c1c84401fe038d634093e4043579b3681ff4401af8c8b6065f030fb3bad433bac10081d9dd6601980bdda16ffca415087394677dd089ff5026b809dc05eee3efbc95737b980cde9c7df7991f5dd95c092dc7a8369f9ce739ce602f774d030f19164bc6d0649217d72a1372c51d0f3a47ba01df908067ee767419bf477fabd9e38dd303524e00d1dbec36017bbe4e1206b87af810ea1636f361a24e8b15041353e94f23ac4a40d5c1c046e013f8143cc06559e05a5ad69696960cd8be0d03a380ddc9c569012f9a93f5be018bd2859c0f7a43bd0f2776a9806dfaa745c0f7e059f6f52d6b4b2835934060ed3f73c6b5bb04368c9f5a42460878f92a00b1a5102b922b70ea9e10c401a3b7d86f9530243e4c023f7b4c036fd6748f7403bffbd519fba01ef9032bf9ce2a1d42c6de6c909a45800680025e0e000e03920107543f2776a9806dfaa2f3c320e059f6f52134b2835934060ed3f76035222065553d302b61e8071e0950058d29ccd471ba6d89f5a42b8b6e5f4bfb2a9fd0a882a933c0b3edead02d8bd29ba2d0631235b7e84e59410a5f0012b3c4b0cd2e0b17639a7ee78d6b64004feda2803bc9205d7693d60ba7ba4b3e4f95e09eb18138229cdf82d21ffa5fd954fe854415499e059f68081d884d2ca0d64e906317b0dd168a0c7975b6c671418666ae38e30193b8cfdaf1ad6c87864596520e75ccb00f4ce300d5d63a093f67726ca4feb754c0189166953cce066f0257b795ea904d2c92f11c01b771bf845c1eb6d95e66a38dd36c37502d16089d3a7067229abac43d1c70be59e40197fac496e08d704e3b2299784c3c17afd4aa06a74323dd6c013e02ecb8cce3e696b302009f0087c0c035203976934cb3c1004060e604925a03574b1ffc1aa3f122886cae6e7f059ff54aa004180b497d8649fb3b9365a4d5506c4b8b857998c0d9239c8a6adb0f42817b0eeb05ebaea810582601eaa0700cbfd835910243921350aef0046edc7c00bfa9132f098782f5fa90393a191eeb6009f0101f7b60183831de015117e12d7602977f06a4072ed269967820080c1cc0924b406ae963eb3c8032ff5892dc11ae09c7647f1cdd321b2d26a9b2d3122886cae7ce7e4303c27b11e2a2b2d6604013e010f8183f1dc7b1ab92a10071d23122d302e2bb9d3a8e374da8fa59c3625f61b66dc6e9d1bf1d4b6a9ce6e990d969354d9698914436573e73f2181e13d88f151596b2cec0886d00036cdaba13d8d5c9508038e91891698d4c975d1ba751c6e9b51f4b386c4bec36fc18ec2a00efb2d8187c0dbe1430d880f1e10a0bbb67ba040c762391e25adb2ed6fc10ba38107d23be0377d3a016b81fddb50d6924b5a49246cce08a780d7b2f7408fc
end
section
def P8.y9 : Nat := 0x3ac1a4b686aec390f3579d3391886c9400a8fd43e4e1027dc9eb5a5a43f0807fdc2010f024b85026a334c6249540c2e354792179f08cfc919be691092b03f3e0c3e61dc35475a7d6cd96723702cea8973e75d1f753a668f1604c7f83c70143a201339622fdefa082f3da4b4921a2796d7c013ed4f9a5d0274f59b55f86bc07dffc02ac138102b7ac7425798770d51d69f5b369582cefce18071f0c40ce0487a605b763bcd5e6ab46a39a290040ec0387e75506aacfff7fc548d270019e016f704af00cb9e2be602c76c01f91e4a3ea290131d500e3e18819c090f4c0b6ec7595655a350cd32f238d5449b881032806be009f66cf9a5d02043d66ff38fa8a404c75400ba33056f58e84a247d78256d90e46c58736e431893186f3f09cf8029f8027d9b3e69740810f59b02fc2070992835567ffb900085ec0d6e07b7f8044c2e8109e9816dd8eb2acab46a19a64802076010385441ad7ffb900085e5a300e1e5f82ea7f4ac1675449b94841053b75b5b36704b19cfe7581c5d91350d4313026264214106b600fe0217be60c7784218a4391a010cd24b254080e5bbf2558cbae8fba9d334e998e3a012bb0c31d958dbc3491dde6c04805c7e6d56c2b7f00eaed6969249eb077fe656daa55a6250800bf7002de04373f8020a9233c76b41039603577ee7d04227e07d84a20ccab3c3467868ceec785ca1f11018392161f08dfb039140c0714bf6ddba601998590db21b603077e6b90020f8323c901e380c1ff080e6eaa05022730f25a49279c8dc586c66b5b1a18b8a589fb9f4108b38057d80c1e16c000ff800bf606ef8152b6e99f83381ecab2ad060a243ea198095d980a7f83e0adad2d30c50fc2083e4802976123343468c07e0a1e0b5f412102adc96b49200bfa383e16849d55c046fb77496844391b9cda127e349154a48ac68028781e81633d19119ea5afbf7015fda481c5c090ff21d1d55ba7b7f20307a00ea1da1a7b80b9c8eaadc7afa34b4b6336342419b19b1a0028249a0b3c014fc902dfb86050277a2696c804d30800edda7f6e019f8465ff897306d327f99f73809be03df01278502efc7311c451980f1c92606834e026fbe4d63a07078ff8bb8ced30206a912e60d24d4624c6249540c2f414f8023c14117fc1df8e418414957930131e7daed12d650adf700d5c12320a51917326995793e08068f3ee5c311c00e46d80f1c92606826f80137e74013fdc0307a00ffb8016f02fe01820dc539984334d9be6dd3e7236984128cd8040597249ed365924038e4d391b6cdb909249a0b380afcc008d06f9d709ff2f8005f806de1307015fc2f6050858da000d5004604edc84925a5059944551ed391ba6d29927812af6e110038f0061e070f561e6dc91a1e72506318c63f8701a60e062703378271e887f6e348015e013f2420a05f72592d0b8540e1e01f76cb24b5ad3ce46db3fe0ce2ae9a64052ec3bd44ace10471824c2e904e5809bf3b829b34caeb48033ee008bcf53de21b436c07b939130ba1e93189924a08bb2401352b600e3d0abc036f7f03bf20456cd3601c76c05df0f103db8181cfd6f9b6d3912213fffda01b7b718073c191e4b1162343ff800c638123c110e879f3d00dbcb2027e2b60766da1134e7f975f7b00d7903009fc0fe0d0273e0f180a9ee00d7fa868a41a074399ad8123a62809eedc54c046ee73afc58f421f8e45f4032e68920032e402a11f74c472894e1fce64d32a8e84034633176f9b605278e2bb3c099ec107e074fe6800f9dc0065c01bfe498804bf2f4f53f3c09ce0517eb3cefb6c036ed8bd5c0bce0237875300daffe0e0c8590dfac08016f4a03a72d69d89ce7734e918957ca2248ba0507998ce4e67030497e4e8abcdb634dd2b4161ec4506b6109f27f9b37d1c74dc78115b066012f0057b07e35261c72d6142820e8e840347a0a7f9262012fc00b7ad077bfc0b7013d3aaac1a74c9ac630cda54f1866c60ced87135934032e5a4624ef503fd8087dd602d3c619b68e227d43718b3ebae46d6d24c43f847a1edb2bcd560b2839bc35048f1273e4db71b6d571c718099db6d009e8b770480585ee08976027761a4ae87b064d6402058dc8dab1b91b094fdd703a60e8ff00962fea845fe60804261b8c33695dc33616010a31d5099637236b8523072604488074c66df471d371fcb6e17094fdd07d780bdc0c4e02777caabc32bcc9a6db33820e2ed231271005123760cc025e00af600ff6021f7580b770cdb47113ea1b8c59f5d7236b69236fe141cde1a82478939f26db8db6ab8e38c032f75c418ecc1f094fdd07d781e8d04383eb60c9ac8040b1b91b52465b875a4624144180e5770cd8c19db0e26b26904a01ff5f4669b99b4923a7555834e99358dd38115ff1b0e26b268065c910940397fd7672733618f83dc1f84085f4027a2a360430b5f33b6da013d16803479f83ba81080cdf6819fd8c10507b015babcc9a6e95e6d697f94fbe2220fbafdb6579aac165073786a091e24e7c9b6e36daae38e30133b446c1770ec04eec41fe184a3e80504145a801850b7692d6b60c9ac8040404010e60cffc04e613ae9f4687cbd03de8d9a7528016711e9d3a605093e47176db4027a2d006bfcda266588bf538e1015336969a0e6fed033fa7048b9e136f040d37f9a6ff34dfe69bfcd37fcb74072be4f93e5401b37f5d335f5b47f806f836dc8047d9007fc04ce5c419acbea1f50cc0350fb8d377d6e295c23caedcc8539a01f082fd0f5a186707c3eeb96ef2920d21393a03d70082430b169835a5a4b633fa3ae38fba9c2e8042ef8ff5e9009dfcda77117e1f4577848bc060ec04fe02c00f93380a044be1df71201c7012bf2dd46a7840fca500be09de744101df2a87068c3c027dac8c0a6cfd780f7c058ed249692d2c9a61601652745738067c2125846b7cdbfafa334dccda34f05553a4bffa7d08148671e0b5a5b242d80eb9ccd387bfcc055f6ac075e03df0133969268c19d300d43ee34ddf5b8a489b638c769f9b4e8e3a6e4e80f5c036a8130a42b923a74e9aafbc0a8e90cf5c344177c4c1b2e388efe738004fec063e01970077b711175c4d593c386203d0c886114ab7504a03d09c1c04ef0227a62ff82f52a714330d05f4067d2078cfe8eb8e20000dac0bc903ba2ff002de03ef5057f6780091138dbb60d6c62484980eb9ccd387af3a2080ef93436005573d71610968051ad0842d0203f518bf26c534991b0a4686fb89020bf54ef3f870009fd80c7dc82ac1cc638123f8102f221e7cf4036f71a050c5810bc4030e0f7073750879a0ed1cdfd9cdfd65006ff374deb08524f40110b45918b80fddd327fc6a1f71a6efafba009cd7ab2042088706afaac7e3241323faa0826c3d00fdfac8df58628e0d989d618be4022f80fbc078fc3bc9792f407792f713dcdee2546eedfe7a3838020c9408ad01db69336a9906d8c2a605ca293f3b956f9595502c34c017e00cf007427af8703c7507f8197db80537271458e2c17f1008dd1350d4350cc07f1e40223b3405af0e12538381df3c33557cc04af2300cbf1d5387b39baa6dc8e9b393bece6d9baaaa859d42d2aa2a59b54c5526c5a4ed6b7f23c43b11c702f5ce7f86cf093e499b85a1812492168403f809ddf3d4313022ee07b2021b80f9c20ad64402d20fd9e1805aef938d138d050ecb7ad00d7c211118ac9a04476d8ca9f8041fc
end
section
def P8.y17 : Nat := 0x1e7ce801fe967480017fd6d6f4015f039480297a1b46642ac5a63baa52ae63a10b0af62736d8603570133b68cd200cb9afdda60141ad25a4924844b1110db80d1c0d6e7b0038ed8b1244cf9a3331d49990c8924c60b41ff5c015e0197a2121f01a381adcf60071d8040ed6b7b126019f34667849f24cc868112492168403f809de079f02e79fa407dc5817c4d6d2d30c54047809de0bcf092c71c7d1c00e4c39014cf3fdfd36c00ff0097a2eb6bf607290052f4368cc75298eeac2ae63a705d857b13a3ec3c0071e01510da3348032f39e7011fd1bb800cfa2bace0cd7ebbd1d6ba6d9d34aeb6cdb368d1a3468e38d1f4e71a336e374e46db3a74e9be6e9e3b13a3ec3c0071fee02a55b68cd2a1a539e76c9401fe8acb04c7c201027841186eb09f901b5c09310899fa022f806a010f6c7d1a736af269cdc91a3468d1c8f1d39c69cdb7cdb7736da31a6dc6db3c3989d1b98787d1a256d2b04d334f11a737394f36ad276052bf53ff3be71959401ff460058f011792c89e2602eb969249417ff5d6270271c92d1c84032e7e924032e4d12a52704d3be5c985d1f2a5a87c026792890040f2226e10f9383ae056880d7b50103da9068195afdbd00e34b6cc9b68cd8927a63ba9955cc7400dbf6154a367f704012dd9a09c2736e9403bf7f4b4f7889644f14739f4700391ba7200cdc968541a70137e9b62009f3564911c362db5fa013f4b068732cf9c7d1a3468e38fa3e8e38d29b929c91d1319f4a719f4a9d1f4a719910c23ee3edda3ccb3e850ccb13760847719fe9e801fe9689a64a00df8d17e8161d28e734708fb23739126b48ac9cda6cdd50b1c05bf745d0067c086f005ffd4269832260c88404e7eb3d4fba38275b54d5f4b21d46da910045ead53e835367dc4968e7254e361a2e072424d36670fb8f47d1d1641908fae9d12e9d162cfa0c9332b2dda0c88ab3c467cf0eec019bb9cf938027767f772f9c006f9032d1011fcea6e9cac02ab80f5c92d1c0103b2ce48493064d12527de14345fd380bced0644559e233e78643e8ab3badf2b9cf939cc046eeb933f03be8f9c9dec1c0ed6d48210df209f7ea5ad2d2d004f9035b08168181faa063e10cf011fcea6e9cac02ab80f5c92d1c0103b2ce48493064d125273f4d60d17f4ea6e9c027bb4191156788cf9e190fa2aceeb745ae73e4e73011bba81f91e3e7277ae916a41a6b0503c0c4fd38ba72ec7008cef90089da01f7a24b49694113b8dc9deba45104c78151fac02842094175897e9ac140f02b3b7a7174e36c7272e3d6802fc029e02276845d125a4b4a089dc6e32dd2288557d91403fe028769a2e9fd74c0b2ec098edb019bc8837fba45160177807fda346849631a0375e40077a0fde880bfd2f9f086f81ffc06fe03971dfad06019dd67c9dd66a925a4b484d303f87809de09af4667809df580d670271c93f48065cfd248065c9a254a4e09a77c98561747ca96a1f0099e4a240103c889b843e4e0eb815a2035c04bf6a41602df05e7b00e3c406b8097ed4824029e016f6401bffa02afa00fbd3e26a6e9be4b821c8dd3a74e40017f6b4fa53805a72ca02ce7ea096708dece7a048e6c00eaee3458ae34063e02065a20c97ea033701a380bddad01839a75c052e7954891cd69862b52f006ddc6ab8d5c571c719fbdc82edeb5968900a7809bc053ff4025ed02c03ef4f88b9ccdb8e7734e924a72424c6265251c8d02d3c68d41054b3a4afcdd003fc025e8bac0023f0200dddb46694a531dd582263a32c2bd89d1b0c0b6eda33011bcf07e8b6d19f49dbd63d4fa34b442e46b76f7a0002bc07ae49c5253b9a74928644cab77734e8d030bf535f3b202738f99d189f6c8037cd4b60027f600bf0b5443ab2e4d0e2002779ce3e9cc0727eb3c07c3b59006f9a812fc083fd4850840078e057f00d7f59e6fdb68cea74d4052e4200afddbd026bfdbb576ae80a1d956e66cd174058723acedfc01ff865b6c5d4e9032a0050e6b00017f3a019700fbd3e2fa5b4e6db4e66b1249353999d1a05c7a6023768bb5cf00f8a7e8065c116ff50baf8006fdd256a6b0a204db500878037ef5d07b0e6d19f318528dddddc4898e8cb187cdd4a34e312622805cda33e0103b1ccdc7c8ee34423807be8c0023f7ae104e92c9b68cc03ef31dd582263a00b5fb13a3405ce02e72dd6746e02cf8119cd6ece9000bfcb00bde7734c00edfb138078e02e72dd679ff69ef7d74121498e77739c51bb8298e802d76d1202e7249800a5c9339a7a013fc2fa025722003fc055ed249029b938e21c8d0ca1201f3f59eefdd256a6b0a204d3d006fdeba0f61cda33e630a51bbbbb89131d19630f9ba9469c624c4500b9b467c01c766399b8f91dc6884700f7d10a278295dbd5a03c7a0080e03c77f3f806de02ef7260004faaf89803fc045fca75d018b84d8054dd174cd7d719d3a74e86e9925ad4048ba1da484d8103339834224ddf0b0f8239e3e8feb9ce9911b5b028b9aae345ce86db1d739c4ae10e0eb9ce2572370fbaec00cfec128b29ab20b4f7beba090a4c73bb9ce298e0a63a00b5db4480b9c9260029724ce65dd009fe5a033725913d5ba51780b5e08578e6238982f101f830bd05df4027f89d7d109edbb44131e0547eb00a10824c9c426ee009dfa22add803fc035ec82118f64a3a041f01dfaa0297e44f4064ec940133b059cd2ea0e739ce0eba8391b87e07600cf68047d904050ed480cefd59101438081e800dbdd44032726800e398c7edf6f24a06bf4cb7c2840bd8152e0297604bf804be0f913e0103be418fd880c5e054709b008930812462ee715a484d8102a3b49835ad25f7702438175fadd8d08e739d3223c5319b38873eb6af3a1b6cf6340b1284532e73895c8dc3ef7a5e3da215df02f3808de18b083b7b17e8535f03fb0b0033c0cbe492492046785a3528d1a34014bb8027725a4a00be883ffc0eae0307eac880a1c040ec40607ea7f1f013bc387e70023769217502a3b49c5697e47b15280c9c171e01ffa15fcb4066e4852612040fa5abd8053c04df02d8004bf004020768c01f77399b71cee69524a7250138ec4e0353b469f9fcb4044fc4c8901af82b7c9aeb3ddf
end
section
def P8.y1c : Nat := 0x2a1307a75ca4cf45c01bf6cbc0b6fc0065da53a2cfa90fd945b76d19cf93e8b2068f7311c45261ca52fc803fc0c7ed803776d19807de63bab044c70081f0af625361816ddb4673e4fa2401fe062f7ac0222133300fbcc77560898e0103e152e2c028085e02f7454501bbb6944925ce68e39dcd2a494e250694f1d894d8602e70173b49fbfc0e6e049f03038289e7f3f200ff037fc32846127ba501bbb6944925ce68e39dcd2a494e250694f1d894d8602e70173b49fbfd5c04a1c9e5267bdf7800e2f39c680427e71a70169cbad2208289d3da810bc07ce03776d28924b9cd1c73b9a54929c4a0d29e3b129b0c05ce02e7693f7fa38dfd7027590ae48e9d3a6d0249256fae858f49168019f44166f402b7004fe0a015bd3a6d803ef760618a808f440201970fffa201d3ce70044e4b5904805ffa911fcfef6ab4454097e0b67425fb2012d18b280ddc09fed01f3f50aac214e4542aa259a649a7c8b60aab09d100fddc01439c509021e9104edd22ac02decac01be0cbffe05abb4d2e883da212a949db8061760297e803d79d40acecff0f8009fd156dba1b66c05be086f20e472588cf17e16476d020b3d26ab4454175e0a9f6d0401abb3ff2483d4049edfd3da238870047311ce727d7236d6e226e425b84536c0008e6239ce4fae46db2227d097c4549df5f36d1d36e4c9a669d3a20f6884f6b8591d0a5f3acb7a88d48a8591da846f49aad11569dbdfad9be00d78580f935daafe26f9b6ce9be6ad48e7d7d1a3a6d44ba74029d1142b41a5df1426202d3c07aced0a3f3a01ffbdc32da76f7eb66f8035e009f8db3e56acac01be024f6fe9ed10d77f3cfcd1406af4c094ec44e2926a890a9786d3f00237810483b49c5697ff7ef7eba600dbf18db3e4d6019757936806dc84a398894739a38e38db62e46e9c8dc988bf911c57eb91ba72006d09c35bf5d3a74da896604f5a082786d3c050f1b63a973602579180c5d8044f02c444a4e08d7680c1d90169e0604770ed0a3f3a01ff22a03fcb40721b4ad8035e8a03576c9205342a5e1def862c00b4f03022547045b8219d88060e04272106f0d9fe2f50423c0c0b224ff1e93514027fa03fbc687af3d00dbc105f1a243c036f09038047e77f8433b101e1c20de2b5fc53fc7a57a01a8b67eb5b5bf40c4f1cc4711493ab2adcda6cdd3a15be004dfe8040f64501d3b018bc721e5725049a6faeb7d75c90d37c1fc04781bc06ef1cc36e229234925952f8866d0b66dd42a54c7e87b42d1f474022744d0bf5c71c71c7c60d0fd71c719fb9ddaf2581d3753ea2cf475433f5a00ef625961b40c0b4082e0edf15b78b7dc475e12bf066bb05e3a08bd2009fb65ac04be4200afe0fa89a0917655b9b44b011390183b53d2e12280717269bc554aa45fd6b5fc02a04ff1199fade500deb0077809bdbc8f5f4730db88a4c52848bd2009fb65ac902ffb01e3d441ff58277dd21bc04ef8c029d815a0ed86d0302d020b83b7c56de2df711d784afc19ae4c08120ba6f6f23d7d1cc36e2292538c492d097c1f2cc85d404b211066d29b36ccb60a05b5cbab20edf15b78b7dc475e1f4f660bc74167807fe5adf26b1d0383c7311c00e46c086e4981a09be004df8f8e9037707f7519199fad00979bd600ef0067c1500e3d3e4fa3986dc71859251a0b89d175deb62e9aeed72adb32d2654031f7ad56501b7934e897d1ce68fa39cd892538c492d2997d894d29b468d1a1ef50b7794ce85c03df46d63e7400bfbd9c7fc6019fa3ef54a45d9cde70e205843a399139c69cd39d043026bf5525fa545f07a8b168da28d0b1a022f0147c3a9098ab00b18c6a0023e00af8d1910151faa2cfdfe4a0f8604d7ea9e1704cb83a9c969c53f87debb5ba4328037f10537c457fddc400dbc3d9e03a7e5115fe971001b6a9b98140d7deb28073d9718f5012f807fc0c0e4811ddce7005ced01839281d700f7e060930d926c1a01cf201afa3ef54a45d9cde70e205843a399139c69cd39d05fc050548bb23ac738712868d1d16559ce667467292650092e284b84ed3831ddc97792b9004afd006491ccce3c41208022bf545b7ab99c033ec02df888afc027e8a371d0103e204d7602bf4553dd015bf012054f3554d7c0c11aad958d0b28be5005f9adae0fbd443aabf91493c4da4d0f3f8b1a9ce700b3e401abe1001e3f50a88df25912d692d68027c8092d25a492d288af96f149b00177d5e8e8065faa52083c47736da7346981e21dfc460d74f00543c0203c174bb92ef735c802578e01a5cc0a06dd9402de59718d0136f052bc008efc04c72ab0b3c2b7d6a222af6162293c77b8b1e803af66c07bf3fe4fb011b8037f16703047ce46cab6d9436cdd368370084b07dea208a00cf0aa904348e9bb9b6d2a44a468d1d34694d9ce66736d86c4e2beb2e9d3a74e9d3a31417f1c014a566003c75683d003c7a19401af0097ba7cac015f15c1f406ee1050944495452293d41d188997fa2263f8a63c70076012f74f95802be2b81ab316e841425112551342dddc699b745a342149c61e00a8702138a25c136e011f4557b583ebb4e9d50d9683600af8027f45cb96028058c4c62556dbe6fa3e8cb3930e05ec8fa3e8d9be83ac53a012bf2e526bf99cbd088f2d511032deab6bc180ba7c01aff91e1a3929d1b4a92539232a4b4a6ddccc66d86c4e29a5d0099cdd8e0ba71b338047d162e6a00ff2065bd65c4a41e26d806a4ff8e33177cf05a87cc04af23bb23bb588d2300dc685376ed51100053e1147c180ba655b53a74aba6e9b41b0057de8027f0356734b48baa9e93886bff0e959f403be5912f5aa02c70ad249e58242b8c492d097c453aa6cdb75016bb53cee975064bb3013b8500e3b592013380f1d047f0001bf46342c0177b03ff9c527f8631d9d4d1d2b3e808fd912f5aa02c70ad249e58242b8c492d097d30cda5366d991ea434f2ae25274ba82f5dacc04ee14038f2aa44804ce03c7407fa24b467535fc
end
end
end
