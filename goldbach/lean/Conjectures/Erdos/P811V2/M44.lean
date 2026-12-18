import Conjectures.Erdos.P811V2.Digits03
import Conjectures.Erdos.P811V2.M40
import Conjectures.Erdos.P811V2.M41
import Conjectures.Erdos.P811V2.BatchJX
section
open List renaming not_mem_nil → Z4, range → Z5, mem_cons → Z6, mem_of_getElem? → Z7

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace dL

end dL
end
section
namespace aY
open gX.Cover gX.lO nD
def cXw: List (Nat × Nat):= (ahZ.flatMap fun r=> r.coeff.pairs) ++ axv
def aAs: List (Unit→ List cZ):= [(fun _=> ay1),(fun _=> ay2),(fun _=> ay3),(fun _=> ay4),(fun _=> ay5),(fun _=> ay6),(fun _=> ay7),(fun _=> ay8),(fun _=> ay9),(fun _=> aya),(fun _=> anq),(fun _=> anr),(fun _=> ant),(fun _=> anu),(fun _=> anv),(fun _=> anw),(fun _=> anx),(fun _=> anz),(fun _=> anA),(fun _=> anB),(fun _=> anC),(fun _=> anD),(fun _=> anE)]
lemma dPq: (aAs.map (fun p=> p ())).flatten= ahZ:= by
  simp only [aAs,ahZ,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
def eAe: List (Nat × List (Nat × Nat × Nat)):= [
  (258,(aV.triples 15 5 3 15 0x240650c44c355c904899308130c421c5c2438b808713080f0c44961c0928381e4860ac90c0d92180b24105)),(259,(aV.triples 12 5 3 16 0x951945098650186ee3900c381879a4871a4c5394c539205b8405b8005984053840538005184e0382)),(260,(aV.triples 15 5 3 15 0x1220649450c355e10289c304130c421d1c143a3808743040f0c44961c0928381e48606c90c1592180b24103)),(261,(aV.triples 14 5 3 16 0xd5064bc2186f0061bb83900c0e061e1c287070b14392c50e5016382058e0016182050e081438005060b00384)),(262,(aV.triples 15 5 3 11 0x1ea0651540c96641052c82064f0c449e188734305e68607cd0c04961c0928381)),(274,[(18692,7,0),(16644,16,5),(16646,16,5),(16645,20,3)]),(276,[(24834,7,0),(16642,16,0),(16646,16,0),(16643,20,5)]),(289,[(450,4,2)]),(290,[(897,2,2),(913,15,0),(2468,16,2)]),(291,[(450,1,1),(448,11,7),(2468,12,4),(897,14,6),(420,16,2)]),(292,[(897,1,5),(8642,5,0),(913,11,1)]),(294,[(897,5,1),(913,5,7)]),(321,[(420,3,6)]),(322,[(897,2,2),(2468,5,0),(913,10,6)]),(324,[(897,1,5),(913,15,1),(8642,16,7)]),(325,[(420,1,0),(416,11,6),(8642,13,0),(897,14,6),(450,16,7)]),(326,[(897,5,1),(913,6,0)]),(352,[(897,1,2),(913,11,0)]),(386,[(16645,5,1),(261,7,5)]),(388,[(16643,5,1),(259,7,5)]),(390,[(16643,12,2),(16645,12,7),(259,19,4),(261,20,1)]),(402,(aV.triples 15 5 3 6 0xd60821a810432020a250416c6083388106)),(404,(aV.triples 15 5 3 6 0x2d60815a810252820de2040f4408348c103)),(416,[(325,11,2)]),(420,[(325,0,3),(259,5,1),(321,6,2),(291,19,4)]),(448,[(291,11,3)]),(450,[(291,0,4),(261,5,1),(289,6,6),(325,20,1)]),(768,[(17157,1,3),(17155,1,7),(16643,6,7),(16645,6,7)]),(770,(aV.triples 15 4 3 6 0xf12413b4305ed0417a4303e90c05a4103)),(772,(aV.triples 15 4 3 6 0xf1840bb4303ed040fa4305e90c05a4105)),(774,(aV.triples 15 3 3 6 0x3e860bf4303fa180f90417c8207e4101)),(784,(aV.triples 15 4 3 7 0x4c104130408461022f04183c1050f040eb4904)),(786,(aV.triples 15 5 3 6 0x1c2082f6c1042792080f04181e08183c102)),(788,(aV.triples 15 5 3 6 0x46081c7410227c2040f04181e08283c104)),(896,[(259,7,5),(261,7,5),(16643,7,5),(16645,7,5)]),(897,(aV.triples 9 5 3 14 0x1ca8ae5238b82c5c0e1e8d0f04879343c1a1e0407420391514928a88c560)),(898,[(259,0,2),(16643,5,1),(261,7,5),(16645,7,5)]),(900,[(261,0,1),(16645,5,1),(259,7,5),(16643,7,5)]),(912,(aV.triples 15 5 3 7 0x12504164a081c90105920206d50411aa083354102)),(913,(aV.triples 9 5 3 7 0x69512ca45d524aaa125582228cd126)),(914,(aV.triples 15 5 3 7 0x1e50415aa0833541046a820490041520081944103)),(916,(aV.triples 15 5 2 7 0x9c103d5041b54102d504124010590040d44105)),(2306,[(17155,4,7),(17168,7,0),(17169,7,0),(17154,8,7)]),(2308,(aV.triples 15 4 3 7 0x3c41020f840bb4303ed040e343116d0c41a4302)),(2310,(aV.triples 15 5 3 6 0x25208139c1036986040f0c441e188734303)),(2320,[(24834,13,4)]),(2436,[(258,5,1),(259,7,5),(16642,7,5),(16643,7,5)]),(2438,[(16643,5,1),(16642,16,1),(259,19,4),(258,20,7)]),(2468,[(259,5,1),(322,7,5),(291,14,0),(290,19,4)]),(2816,(aV.triples 15 4 3 5 0x3c4102ed840bb4103e50c0814303)),(2820,(aV.triples 15 4 3 5 0x1cc1022f840bb4303ed040fa4302)),(2944,[(258,5,1),(259,7,5),(16642,7,5),(16643,7,5)]),(2948,[(258,5,1),(259,7,5),(16642,7,5),(16643,7,5)]),(8450,(aV.triples 15 4 3 7 0x3c4104ef0c473c3100f2413b4305ed0415a4304)),(8452,[(17157,4,7),(17168,7,0),(17169,7,0),(17156,8,7)]),(8454,(aV.triples 15 5 3 6 0x3520820a41056986080f0c441e188734305)),(8464,[(18692,13,3)]),(8578,[(260,5,1),(261,7,5),(16644,7,5),(16645,7,5)]),(8582,[(16645,5,1),(16644,16,6),(261,20,1),(260,21,0)]),(8642,[(261,5,1),(292,7,5),(325,14,3),(324,20,1)]),(8960,(aV.triples 15 4 3 5 0x3c4104ed2413b4105850c130c305)),(8962,(aV.triples 15 4 3 5 0x1cc1042f2413b4305ed0417a4304)),(9088,[(260,5,1),(261,7,5),(16644,7,5),(16645,7,5)]),(9090,[(260,5,1),(261,7,5),(16644,7,5),(16645,7,5)]),(10496,[(17168,0,0),(17169,3,5)]),(16641,[(774,7,3)]),(16642,(aV.triples 15 5 3 19 0xa62618cc08a0901948f120c5a0c52281ca4503928a0721922c12a4580548904499208930c40a418843c9840517080a2e00144c2520312)),(16643,(aV.triples 12 5 3 27 0x3519454314ef906af1144f394ee390cd186ad106871848798687382673064710447302a53920538405b8405b800598405380a4312a43108430484b0484b008490484300)),(16644,(aV.triples 15 5 3 19 0x1e6861b4c089488192cf420d580c4a281ca4503908a0725928c0aa518054a10249c204930c40a418843e1820547040a8e00150c1520314)),(16645,(aV.triples 14 5 3 27 0x2d4192b30c4a421066f044bb8390ae0e49381862e041a1e186870e121c182670c191c30447040a94394058e081638005860814380050e0a90314a40c4212302848c0212102840c0210302)),(16646,(aV.triples 15 5 3 11 0x2c0651d40c9698112330229140e52281c9450390498621880c429018a520312)),(17153,(aV.triples 10 3 3 6 0x7f047f025d045d0293069106)),(17154,(aV.triples 15 4 3 6 0xd2241ac8902532411b8b044e241090b00)),(17155,(aV.triples 12 3 3 12 0x7c411f9027cc09710290c124b049241a490490c1a41066ec013300)),(17156,(aV.triples 15 4 3 6 0xd2841aca104538409ba3024e840a0a300)),(17157,(aV.triples 14 3 3 12 0x7e1047c3047c1025c1049230292106921029030690106903022e300c8300)),(17168,(aV.triples 15 4 3 15 0xd61025304114c106530408c810432040b449046a840b20106a8841aa2104a8241aa090208241282900)),(17169,(aV.triples 14 3 3 10 0x96102d0106b2106b2104b0104b0906b0902b0102309048e900)),(17281,[(258,7,4),(262,7,4),(260,7,4)]),(18692,(aV.triples 15 4 3 13 0x16a110b20c094c3025304094e102b10c40b0102c88c0b20312a8840aa0112888c0398310)),(18820,[(16642,5,1),(258,9,7)]),(24834,(aV.triples 15 4 3 13 0x1e0910150c42c8304530c114c104532410b01044a0c4320314c82c12a0114a8241220b00)),(24962,[(16644,5,1),(260,9,7)])
]
def cZA (u: Nat): List (Nat × Nat × Nat) :=
  ((eAe.find? (fun k=> k.1 == u)).map Prod.snd).getD []
def a8l (p: Nat × Nat) (t: Nat × Nat × Nat): Bool :=
  match aAs[t.2.1]? with
  | none=> false
  | some rows =>
    match (rows ())[t.2.2]? with
    | none=> false
    | some r=> r.coeff.pairs.contains p
lemma bwD {p: Nat × Nat} {t: Nat × Nat × Nat}
    (h: a8l p t=true): p ∈ ahZ.flatMap (fun r=> r.coeff.pairs):= by
  unfold a8l at h
  cases a: aAs[t.2.1]? with
  | none=> simp [a] at h
  | some rows =>
    cases b: (rows ())[t.2.2]? with
    | none=> simp [a,b] at h
    | some r =>
      have hr: r ∈ (aAs.map (fun p=> p ())).flatten :=
        List.mem_flatten_of_mem (List.mem_map.mpr ⟨rows,Z7 a,rfl⟩) (Z7 b)
      rw [dPq] at hr
      exact List.mem_flatMap.mpr ⟨r,hr,List.contains_iff_mem.mp (by simpa [a,b] using h)⟩
def e91 (u v: Nat): Bool :=
  axv.contains (u,v) ||
    (cZA u).any (fun t=> (t.1 == v) && a8l (u,v) t)
lemma dWk {u v: Nat} (h: e91 u v=true) :
    (u,v) ∈ cXw:= by
  have eq: Bool.or (axv.contains (u,v))
      ((cZA u).any (fun t=> (t.1 == v) && a8l (u,v) t))=true:= h
  rw [Bool.or_eq_true] at eq
  apply List.mem_append.mpr
  rcases eq with a | a
  · exact Or.inr (List.contains_iff_mem.mp a)
  · obtain ⟨tag,_,good⟩ := List.any_eq_true.mp a
    exact Or.inl (bwD (Bool.and_eq_true_iff.mp good).2)
def aNb: List Nat:= aV.unpack 15 609 P8Digits.n65
def DK (u: Nat): Bool :=
  (abO aNb 662 5 1 u).all (fun v=> e91 u v)
lemma d89 :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=> kN.testBit u && u.testBit 8)= aNb:= XJ
lemma bKz {u: Nat} (hc: n8.testBit u=true)
    (ht: kN.testBit u=true) (hu: u.testBit 8=true): u ∈ aNb:= by
  rw [← d89]
  exact List.mem_filter.mpr ⟨a5D hc,by simp [ht,hu]⟩
end aY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abo
private lemma complete: Complete plan.grid:= by
  unfold Complete
  decide
private lemma QY: plan.lK ⟨0,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JQ: nP 1 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):= by decide
private lemma QZ: plan.lK ⟨1,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JR: nP 1 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):= by decide
private lemma ayE: plan.lK ⟨2,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma adS: nP 1 (plan.head ⟨2,by decide⟩) =
    some ((plan.options ⟨2,by decide⟩).map Choice.cap):= by decide
private lemma eJo: plan.lK ⟨3,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma eGF: nP 1 (plan.head ⟨3,by decide⟩) =
    some ((plan.options ⟨3,by decide⟩).map Choice.cap):= by decide
private lemma xG : ∀ i: Fin plan.groups.length,plan.lK i:= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ ∨ i= ⟨3,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ ∨ i= ⟨3,by decide⟩) i
  rcases h with rfl | rfl | rfl | rfl
  · exact QY
  · exact QZ
  · exact ayE
  · exact eJo
private lemma vk : ∀ i: Fin plan.groups.length,nP 1 (plan.head i)= some ((plan.options i).map Choice.cap):= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ ∨ i= ⟨3,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ ∨ i= ⟨3,by decide⟩) i
  rcases h with rfl | rfl | rfl | rfl
  · exact JQ
  · exact JR
  · exact adS
  · exact eGF
private def required: Gh:= ko []
private def kL: List QW:= [vF.loss]
private lemma outer: kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:= by
  decide +kernel
lemma excludes {ε: ℝ} {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    (laws: Laws ε μ) (valid: Valid μ keyOf (tracked jg (nP 1)))
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 920) (hu: b9 (support p) 0 2= 1025)
    (hv: b9 (support p) 1 2= 4784): False:= by
  have inputs:= Bj (plan:= plan) (L:= nP 1) entry complete hm hu hv xG vk
  have hRequired: Sat (mJ plan.grid (support p)) required:= by simp [required,Sat,ko]
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ := List.mem_map.mp learned
    simp only [kL,Z6,Z4,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 xW
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abo
end
section
open Finset
open dD bY eW eD d5
open jE Gz Dt
open d6 (color Ee cells mapped yW)
namespace tB
def Dh (p: List Nat): Nat :=
  (Z5 6).foldl (fun z i=> z+ (p[i]?.getD 0)* 6 ^ i) 0
private def Fh (i: Nat): Nat × Nat :=
  let c:= cells[i]?.getD 1
  (c / 6,c % 6)
private lemma eux :
    e7R= (Z5 15).map Fh:= XJ
private lemma emT (i: Fin 15): gX.edge (Fh i.val).1 (Fh i.val).2= i.val:= by
  revert i
  decide +kernel
private def aiW (f: Col→ Col): Prop :=
  ∀ a b: Col,(decide (f a ∈ tK) == decide (f b ∈ tK)) =
    (decide (a ∈ tK) == decide (b ∈ tK))
private def dFw (p: List Nat): Bool :=
  yW (Dh p) &&
  @decide (aiW (Ee (Dh p)))
    (by unfold aiW; infer_instance) &&
  decide (∀ i: Fin 15,
    gX.edge (p[(Fh i.val).1]?.getD 0) (p[(Fh i.val).2]?.getD 0) =
      d6.edge (color (Dh p) (Fh i.val).1)
        (color (Dh p) (Fh i.val).2))
private lemma e6n: twists.all dFw=true:= XJ
lemma euo {p: List Nat} (hp: p ∈ twists) :
    yW (Dh p)=true ∧
    aiW (Ee (Dh p)) ∧
    ∀ m,a84 p m= mapped m (Dh p):= by
  have cert:= List.all_eq_true.mp e6n p hp
  simp only [dFw,Bool.and_eq_true,decide_eq_true_eq] at cert
  refine ⟨cert.1.1,cert.1.2, ?_⟩
  intro m
  rw [a84,eux,List.foldl_map,mapped]
  let f:= fun (z i: Nat)=> if m.testBit (gX.edge (Fh i).1 (Fh i).2) then
    z ||| (1 <<< gX.edge (p[(Fh i).1]?.getD 0) (p[(Fh i).2]?.getD 0)) else z
  let g:= fun (z i: Nat)=> if m.testBit i then
    z ||| (2 ^ d6.edge (color (Dh p) (Fh i).1)
      (color (Dh p) (Fh i).2)) else z
  change (Z5 15).foldl f 0= (Z5 15).foldl g 0
  have eq (xs: List Nat) (small : ∀ i ∈ xs,i< 15) (z: Nat) :
      xs.foldl f z= xs.foldl g z:= by
    induction xs generalizing z with
    | nil=> rfl
    | cons i xs ih =>
      have hi: i< 15:= small i (by simp)
      have he: f z i= g z i:= by
        dsimp only [f,g]
        rw [show gX.edge (Fh i).1 (Fh i).2= i from emT ⟨i,hi⟩]
        rw [show gX.edge (p[(Fh i).1]?.getD 0) (p[(Fh i).2]?.getD 0) =
          d6.edge (color (Dh p) (Fh i).1)
            (color (Dh p) (Fh i).2) from cert.2 ⟨i,hi⟩]
        simp [Nat.shiftLeft_eq]
      simp only [List.foldl_cons,he]
      exact ih (fun i hi=> small i (List.mem_cons_of_mem _ hi)) _
  exact eq _ (fun _ h=> List.mem_range.mp h) 0
lemma Y7 {m n: Nat} {e: Equiv.Perm Col} (h: Renames m n e) :
    Renames n m e.symm:= by
  refine ⟨fun _ _ h=> e.symm.injective h,e.symm.surjective, ?_⟩
  intro a b
  simpa only [e.apply_symm_apply] using (h.2.2 (e.symm a) (e.symm b)).symm
lemma cob {e: Equiv.Perm Col} (h: DU e tK tK) :
    DU e.symm tK tK:= by
  intro a b
  simpa only [e.apply_symm_apply] using (h (e.symm a) (e.symm b)).symm
end tB
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abr
private lemma complete: Complete plan.grid:= by
  unfold Complete
  decide
private lemma QY: plan.lK ⟨0,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JQ: nP 2 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):= by decide
private lemma QZ: plan.lK ⟨1,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JR: nP 2 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):= by decide
private lemma xG : ∀ i: Fin plan.groups.length,plan.lK i:= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact QY
  · exact QZ
private lemma vk : ∀ i: Fin plan.groups.length,nP 2 (plan.head i)= some ((plan.options i).map Choice.cap):= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact JQ
  · exact JR
private def required: Gh:= ko [[3]]
private def kL: List QW:= [vF.loss]
private lemma outer: kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:= by
  decide +kernel
lemma excludes {ε: ℝ} {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    (laws: Laws ε μ) (valid: Valid μ keyOf (tracked jg (nP 2)))
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 656) (hu: b9 (support p) 0 2= 264)
    (hv: b9 (support p) 1 2= 16897): False:= by
  have inputs:= Bj (plan:= plan) (L:= nP 2) entry complete hm hu hv xG vk
  have hRequired: Sat (mJ plan.grid (support p)) required:= by
    intro c hc
    change c ∈ [f5 [3]] at hc
    simp only [Z6,Z4,or_false] at hc
    rcases hc with rfl
    · let req: j9.ac0:= (.standard (.coordinate 0 0))
      have ok: req.ok plan.grid=true:= by decide
      obtain ⟨l,hl,sat⟩ := req.holds entry inputs.shape ok
      have incl : ∀ l ∈ req.clause plan.grid,l ∈ f5 [3]:= by decide
      exact ⟨l,incl l hl,sat⟩
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ := List.mem_map.mp learned
    simp only [kL,Z6,Z4,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 (vF.refutes xW)
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abr
end
end
end
end

section
open Bool renaming and_self → Z4, false_eq_true → Z5
open Finset renaming mem_univ → Z6
open List renaming not_mem_nil → Z7, mem_cons → Z8, all_append → Z9

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open dD gQ.Num
namespace gQ
private def cG8: List Nat:= [0,1,2,4,5,6,8]
private lemma dTY: dK cD cG8=true:= XJ
private def cG9: List Nat:= [9,10,12,13,14,16,17]
private lemma dTZ: dK cD cG9=true:= XJ
private def cGa: List Nat:= [18,20,21,22,28,29,30]
private lemma dU0: dK cD cGa=true:= XJ
private def cGb: List Nat:= [35,39,43,47,51,55,63]
private lemma dU1: dK cD cGb=true:= XJ
private def cGc: List Nat:= [64,65,66,68,69,70,80]
private lemma dU2: dK cD cGc=true:= XJ
private def cGd: List Nat:= [81,82,84,85,86,99,103]
private lemma dU3: dK cD cGd=true:= XJ
private def cGe: List Nat:= [115,119,128]
private lemma dU4: dK cD cGe=true:= XJ
lemma cIX: dK cD a86=true:= by
  have h: a86= cG8 ++ cG9 ++ cGa ++ cGb ++ cGc ++ cGd ++ cGe:= rfl
  rw [h]
  simp only [dK,Z9,Z4,show (cG8.all (checkState cD))=true from dTY,show (cG9.all (checkState cD))=true from dTZ,show (cGa.all (checkState cD))=true from dU0,show (cGb.all (checkState cD))=true from dU1,show (cGc.all (checkState cD))=true from dU2,show (cGd.all (checkState cD))=true from dU3,show (cGe.all (checkState cD))=true from dU4]
private def cGf: List Nat:= [129,130,136,137,138,163,171]
private lemma dU5: dK cD cGf=true:= XJ
private def cGg: List Nat:= [192,193,194,204,205,206,208]
private lemma dU6: dK cD cGg=true:= XJ
private def cGh: List Nat:= [209,210,220,221,222,227,239]
private lemma dU7: dK cD cGh=true:= XJ
private def cGi: List Nat:= [243,255,256,257,258,260,261]
private lemma dU8: dK cD cGi=true:= XJ
private def cGj: List Nat:= [262,268,269,270,291,295,303]
private lemma dU9: dK cD cGj=true:= XJ
private def cGk: List Nat:= [448,449,450,460,461,462,483]
private lemma dUa: dK cD cGk=true:= XJ
private def cGl: List Nat:= [495,512,513]
private lemma dUb: dK cD cGl=true:= XJ
lemma cIY: dK cD a87=true:= by
  have h: a87= cGf ++ cGg ++ cGh ++ cGi ++ cGj ++ cGk ++ cGl:= rfl
  rw [h]
  simp only [dK,Z9,Z4,show (cGf.all (checkState cD))=true from dU5,show (cGg.all (checkState cD))=true from dU6,show (cGh.all (checkState cD))=true from dU7,show (cGi.all (checkState cD))=true from dU8,show (cGj.all (checkState cD))=true from dU9,show (cGk.all (checkState cD))=true from dUa,show (cGl.all (checkState cD))=true from dUb]
private def cGm: List Nat:= [514,516,517,518,520,521,522]
private lemma dUc: dK cD cGm=true:= XJ
private def cGn: List Nat:= [524,525,526,547,551,555,559]
private lemma dUd: dK cD cGn=true:= XJ
private def cGo: List Nat:= [580,581,582,615,648,649,650]
private lemma dUe: dK cD cGo=true:= XJ
private def cGp: List Nat:= [683,716,717,718,751,772,773]
private lemma dUf: dK cD cGp=true:= XJ
private def cGq: List Nat:= [774,780,781,782,807,815,972]
private lemma dUg: dK cD cGq=true:= XJ
private def cGr: List Nat:= [973,974,1007,1024,1025,1026,1028]
private lemma dUh: dK cD cGr=true:= XJ
private def cGs: List Nat:= [1029,1030,1044]
private lemma dUi: dK cD cGs=true:= XJ
lemma cIZ: dK cD a88=true:= by
  have h: a88= cGm ++ cGn ++ cGo ++ cGp ++ cGq ++ cGr ++ cGs:= rfl
  rw [h]
  simp only [dK,Z9,Z4,show (cGm.all (checkState cD))=true from dUc,show (cGn.all (checkState cD))=true from dUd,show (cGo.all (checkState cD))=true from dUe,show (cGp.all (checkState cD))=true from dUf,show (cGq.all (checkState cD))=true from dUg,show (cGr.all (checkState cD))=true from dUh,show (cGs.all (checkState cD))=true from dUi]
private def cGt: List Nat:= [1045,1046,1059,1063,1079,1092,1093]
private lemma dUj: dK cD cGt=true:= XJ
private def cGu: List Nat:= [1094,1108,1109,1110,1127,1143,1160]
private lemma dUk: dK cD cGu=true:= XJ
private def cGv: List Nat:= [1161,1162,1195,1228,1229,1230,1244]
private lemma dUl: dK cD cGv=true:= XJ
private def cGw: List Nat:= [1245,1246,1263,1279,1284,1285,1286]
private lemma dUm: dK cD cGw=true:= XJ
private def cGx: List Nat:= [1319,1484,1485,1486,1519,2048,2049]
private lemma dUn: dK cD cGx=true:= XJ
private def cGy: List Nat:= [2050,2064,2065,2066,2083,2099,2128]
private lemma dUo: dK cD cGy=true:= XJ
private def cGz: List Nat:= [2129,2130,2163]
private lemma dUp: dK cD cGz=true:= XJ
lemma cJ0: dK cD a89=true:= by
  have h: a89= cGt ++ cGu ++ cGv ++ cGw ++ cGx ++ cGy ++ cGz:= rfl
  rw [h]
  simp only [dK,Z9,Z4,show (cGt.all (checkState cD))=true from dUj,show (cGu.all (checkState cD))=true from dUk,show (cGv.all (checkState cD))=true from dUl,show (cGw.all (checkState cD))=true from dUm,show (cGx.all (checkState cD))=true from dUn,show (cGy.all (checkState cD))=true from dUo,show (cGz.all (checkState cD))=true from dUp]
end gQ
end
section
namespace Rb
open Finset Filter MeasureTheory bY eW dD d5 eD
structure abW (m: Nat) (d c t: Col): Prop where
  leaf : ∀ i: Col,adjacent m d i=true→ i= c
  fork: adjacent m c t=true
  other: t ≠ d
private lemma djA (q: Words 2) {a b: Col} (ha: q 0= a) (hb: q 1= b) :
    q = ![a,b]:= (finTwoArrowEquiv Col).injective (Prod.ext ha hb)
private lemma cTH {p: Profile 2} {q: Words 2} (hq: q ∉ support p) :
    (p q: ℝ)= 0:= le_antisymm (le_of_not_gt (mt mem_support.mpr hq)) (p q).2.1
private lemma cXD (p: Profile 2) (test: Words 2→ Bool) (w: Words 2)
    (hw: test w=true)
    (unique : ∀ q ∈ support p,test q=true→ q= w) :
    mass p test= (p w: ℝ):= by
  classical
  unfold mass
  apply Finset.sum_eq_single
  · intro q hq hne
    exact cTH fun hs=> hne (unique q hs (Finset.mem_filter.mp hq).2)
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Z6 _,hw⟩)).elim
private lemma cXC (p: Profile 2) (test: Words 2→ Bool) {q w: Words 2}
    (hq: test q=true) (hw: test w=true) (different: q ≠ w) :
    (p q: ℝ)+ (p w: ℝ)≤ mass p test:= by
  classical
  unfold mass
  have included: ({q,w}: Finset (Words 2)) ⊆ Finset.univ.filter (fun r=> test r):= by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Z6 _,hq⟩
    · exact Finset.mem_filter.mpr ⟨Z6 _,hw⟩
  have le:= Finset.sum_le_sum_of_subset_of_nonneg included
    (fun r _ _=> (p r).2.1)
  simpa [different] using le
lemma QI {p: Profile 2} {m: Nat} {d c t: Col}
    (hm: e4 p= m)
    (uniform : ∀ (a: Fin 2) (i: Col),mass p (fun q=> decide (q a= i))= 1/6)
    (g: abW m d c t): 0< (p ![d,d]: ℝ):= by
  classical
  by_contra missing
  have diag_absent: (![d,d]: Words 2) ∉ support p:= mt mem_support.mp missing
  have mask: b9 (support p) 0 1= m:= (gC p).trans hm
  have onlyRow (q: Words 2) (hq: q ∈ support p) (ha: decide (q 0= d)=true) :
      q = ![d,c]:= by
    have h0: q 0= d:= of_decide_eq_true ha
    have h1: q 1 ≠ d:= fun eq=> diag_absent (djA q h0 eq ▸ hq)
    have hadj: adjacent m d (q 1)=true:= by
      rw [← mask]
      exact (gP _ _ _ _ _).mpr ⟨h1.symm,Or.inl ⟨q,hq,h0,rfl⟩⟩
    exact djA q h0 (g.leaf _ hadj)
  have onlyColumn (q: Words 2) (hq: q ∈ support p) (ha: decide (q 1= d)=true) :
      q = ![c,d]:= by
    have h1: q 1= d:= of_decide_eq_true ha
    have h0: q 0 ≠ d:= fun eq=> diag_absent (djA q eq h1 ▸ hq)
    have hadj: adjacent m d (q 0)=true:= by
      rw [← mask]
      exact (gP _ _ _ _ _).mpr ⟨h0.symm,Or.inr ⟨q,hq,rfl,h1⟩⟩
    exact djA q (g.leaf _ hadj) h1
  have rowWeight: (p ![d,c]: ℝ)= 1/6 :=
    (cXD p (fun q=> decide (q 0= d)) (![d,c]) (by simp) onlyRow).symm.trans (uniform 0 d)
  have colWeight: (p ![c,d]: ℝ)= 1/6 :=
    (cXD p (fun q=> decide (q 1= d)) (![c,d]) (by simp) onlyColumn).symm.trans (uniform 1 d)
  have occupied: BZ (support p) 0 1 c t∨ BZ (support p) 0 1 t c :=
    ((gP _ _ _ _ _).mp (mask.symm ▸ g.fork)).2
  rcases occupied with ⟨q,hq,h0,h1⟩ | ⟨q,hq,h0,h1⟩
  · have different: q ≠ ![c,d]:= fun h=> g.other (h1.symm.trans (congrFun h 1))
    have weight:= cXC p (fun r=> decide (r 0= c)) (w := ![c,d])
      (decide_eq_true h0) (by simp) different
    have pos:= mem_support.mp hq
    rw [uniform 0 c,colWeight] at weight
    linarith
  · have different: q ≠ ![d,c]:= fun h=> g.other (h0.symm.trans (congrFun h 0))
    have weight:= cXC p (fun r=> decide (r 1= c)) (w := ![d,c])
      (decide_eq_true h1) (by simp) different
    have pos:= mem_support.mp hq
    rw [uniform 1 c,rowWeight] at weight
    linarith
private lemma cNe {ε: ℝ} {μ: Dist} (laws: Laws ε μ) {m: Nat} {d c t: Col}
    (g: abW m d c t)
    (noDiag : ∀ᵐ p ∂(c7 μ 2),e4 p= m → ∀ q ∈ support p,q 0 ≠ q 1) :
    c7 μ 2 {p | e4 p= m}= 0:= by
  by_contra live
  obtain ⟨p,hp,hu,hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae live
    (ae_restrict_of_ae ((laws.uniform 2).and noDiag))
  exact hn hp _ (mem_support.mpr (QI hp hu g)) rfl
lemma aTP {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (noDiag : ∀ᵐ p ∂(c7 μ 2),e4 p= 659 → ∀ q ∈ support p,q 0 ≠ q 1) :
    c7 μ 2 {p | e4 p= 659}= 0 :=
  cNe laws (d:=4) (c:=1) (t:=0) ⟨by decide,by decide,by decide⟩ noDiag
lemma aTQ {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (noDiag : ∀ᵐ p ∂(c7 μ 2),e4 p= 693 → ∀ q ∈ support p,q 0 ≠ q 1) :
    c7 μ 2 {p | e4 p= 693}= 0 :=
  cNe laws (d:=4) (c:=1) (t:=2) ⟨by decide,by decide,by decide⟩ noDiag
lemma aTR {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (noDiag : ∀ᵐ p ∂(c7 μ 2),e4 p= 922 → ∀ q ∈ support p,q 0 ≠ q 1) :
    c7 μ 2 {p | e4 p= 922}= 0 :=
  cNe laws (d:=3) (c:=2) (t:=0) ⟨by decide,by decide,by decide⟩ noDiag
end Rb
end
section
open Filter Finset MeasureTheory
open dD bY eW eD d5 mD
namespace Gp
lemma ebO {m n: Nat} {e: Equiv.Perm Col} (h: Renames m n e) :
    Renames n m e.symm:= by
  refine ⟨fun _ _ h=> e.symm.injective h,e.symm.surjective, ?_⟩
  intro i j
  simpa only [e.apply_symm_apply] using (h.2.2 (e.symm i) (e.symm j)).symm
end Gp
namespace Dx
open Rd
lemma enO {m n: Nat} {J: Finset Col} {b: Bool} (e: Equiv.Perm Col)
    (rename: Renames m n e) (half: nW m J b) :
    nW n (J.map e.toEmbedding) b:= by
  classical
  refine ⟨by simpa only [Finset.card_map] using half.1, ?_⟩
  intro i j edge
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨c,rfl⟩ := e.surjective j
  have ha: e a ∈ J.map e.toEmbedding↔ a ∈ J:= by simp
  have hc: e c ∈ J.map e.toEmbedding↔ c ∈ J:= by simp
  simp only [ha,hc]
  exact half.2 a c ((rename.2.2 a c).trans edge)
private lemma trace_zero {p: Profile 2} (nd: F7 p): oR p= 0:= by
  unfold oR
  apply Finset.sum_eq_zero
  intro i _
  have none : ![i,i] ∉ support p:= fun h=> nd ![i,i] h rfl
  exact le_antisymm (le_of_not_gt (mt mem_support.mpr none)) (p ![i,i]).2.1
private lemma coI {p: Profile 2} (nd: F7 p)
    (e: Equiv.Perm Col): F7 (j7 e 2 p):= by
  intro q hq
  rw [pC] at hq
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
  exact fun eq=> nd w hw (e.injective eq)
private lemma dRt {p: Profile 2}
    (uniform : ∀ (a: Fin 2) (i: Col),mass p (fun q=> decide (q a= i))= 1/6)
    (e: Equiv.Perm Col) :
    ∀ (a: Fin 2) (i: Col),mass (j7 e 2 p) (fun q=> decide (q a= i))= 1/6:= by
  intro a i
  rw [acB]
  have predicates: (fun q: Words 2=> decide (q a= i)) ∘ l5 e 2 =
      (fun q: Words 2=> decide (q a= e.symm i)):= by
    funext q
    change decide (e (q a)= i)= decide (q a= e.symm i)
    have same: e (q a)= i↔ q a= e.symm i:= by
      constructor
      · intro h
        exact e.injective (h.trans (e.apply_symm_apply i).symm)
      · intro h
        exact (congrArg e h).trans (e.apply_symm_apply i)
    simp [same]
  rw [predicates,uniform]
private lemma cQX {p: Profile 2}
    (uniform : ∀ (a: Fin 2) (i: Col),mass p (fun q=> decide (q a= i))= 1/6)
    (nd: F7 p) {q: Words 2} (hq: q ∈ support p) :
    Residual (e4 p) (q 0) (q 1):= by
  have singled: 0< mass p (fun w=> decide (w= q)) :=
    (Yb _ _).mpr ⟨q,hq,by simp⟩
  have empty: mass p (fun _=> false)= 0:= by simp [mass]
  constructor
  · intro a ha
    by_contra missing
    have bound:= aCC p (fun w=> decide (w 0= a)) (fun w=> decide (w= q))
      (fun w=> decide (w 1= q 1)) (fun _=> false) (by
        intro w hw
        exact decide_eq_false (fun e=> ha ((of_decide_eq_true hw).symm.trans (congrFun e 0)))) (by
        intro w hw h
        simp only [decide_eq_true_eq,Z5,or_false] at h ⊢
        rcases h with row | rfl
        · by_contra ne
          exact missing ⟨w 1,ne,row ▸ a7Y hw (nd w hw)⟩
        · rfl)
    rw [uniform,uniform,empty] at bound
    linarith
  · intro b hb
    by_contra missing
    have bound:= aCC p (fun w=> decide (w 1= b)) (fun w=> decide (w= q))
      (fun w=> decide (w 0= q 0)) (fun _=> false) (by
        intro w hw
        exact decide_eq_false (fun e=> hb ((of_decide_eq_true hw).symm.trans (congrFun e 1)))) (by
        intro w hw h
        simp only [decide_eq_true_eq,Z5,or_false] at h ⊢
        rcases h with col | rfl
        · by_contra ne
          exact missing ⟨w 0,ne,col ▸ a7Y hw (nd w hw)⟩
        · rfl)
    rw [uniform,uniform,empty] at bound
    linarith
private lemma dxA {p: Profile 2}
    (uniform : ∀ (a: Fin 2) (i: Col),mass p (fun q=> decide (q a= i))= 1/6)
    (nd: F7 p) {m: Nat} (eq: e4 p= m) (hm: m ∈ [657,662,692]): False:= by
  have hit (q: Words 2) (hq: q ∈ support p): adjacent 656 (q 0) (q 1)=true :=
    cW0 m hm (q 0) (q 1) (eq ▸ a7Y hq (nd q hq))
      (eq ▸ cQX uniform nd hq)
  have sub : ∀ i j: Col,adjacent m i j=true→ adjacent 656 i j=true:= by
    intro i j he
    rw [← eq, ← gC] at he
    rcases ((gP _ _ _ _ _).mp he).2 with h | h
    · obtain ⟨q,hq,hi,hj⟩ := h
      simpa only [hi,hj] using hit q hq
    · obtain ⟨q,hq,hj,hi⟩ := h
      apply (awZ i j).mpr
      simpa only [hi,hj,Nat.add_comm] using (awZ (q 0) (q 1)).mp (hit q hq)
  have witness : ∃ i j: Col,adjacent m i j=true∧ adjacent 656 i j=false:= by
    simp only [Z8,Z7,or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  obtain ⟨i,j,yes,no⟩ := witness
  exact Bool.false_ne_true (no.symm.trans (sub i j yes))
lemma e9v {p: Profile 2} (cap: e4 p ∈ jg)
    (uniform : ∀ (a: Fin 2) (i: Col),mass p (fun q=> decide (q a= i))= 1/6)
    (nd: F7 p) : ∃ m ∈ [656,920,1880], ∃ f,Renames (e4 p) m f:= by
  have low: oR p< 1/6:= by rw [trace_zero nd]; norm_num
  obtain ⟨m,hm,f,hf⟩ := cB1 p cap uniform low
  by_cases h: m ∈ [656,920,1880]
  · exact ⟨m,h,f,hf⟩
  · have forced: m ∈ [657,662,692]:= by
      simp only [reps,Z8,Z7,or_false] at hm h ⊢
      tauto
    let e:= qK hf
    have bound: m< 2^15:= by
      simp only [Z8,Z7,or_false] at forced
      omega
    exact (dxA (dRt uniform e) (coI nd e)
      (Ac e p hf bound) forced).elim
lemma b9J {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (valid: iE μ jg) :
    ∀ᵐ p ∂(c7 μ 2),F7 p →
      ∃ m ∈ [656,920,1880], ∃ f,Renames (e4 p) m f:= by
  filter_upwards [laws.uniform 2,valid] with p unif cap
  exact e9v cap unif
end Dx
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abg
private lemma complete: Complete plan.grid:= by
  unfold Complete
  decide
private lemma QY: plan.lK ⟨0,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JQ: nP 0 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):= by decide
private lemma QZ: plan.lK ⟨1,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JR: nP 0 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):= by decide
private lemma xG : ∀ i: Fin plan.groups.length,plan.lK i:= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact QY
  · exact QZ
private lemma vk : ∀ i: Fin plan.groups.length,nP 0 (plan.head i)= some ((plan.options i).map Choice.cap):= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact JQ
  · exact JR
private def required: Gh:= ko [[3]]
private def kL: List QW:= [vF.loss]
private lemma outer: kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:= by
  decide +kernel
lemma excludes {ε: ℝ} {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    (laws: Laws ε μ) (valid: Valid μ keyOf (tracked jg (nP 0)))
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 920) (hu: b9 (support p) 0 2= 5)
    (hv: b9 (support p) 1 2= 8850): False:= by
  have inputs:= Bj (plan:= plan) (L:= nP 0) entry complete hm hu hv xG vk
  have hRequired: Sat (mJ plan.grid (support p)) required:= by
    intro c hc
    change c ∈ [f5 [3]] at hc
    simp only [Z8,Z7,or_false] at hc
    rcases hc with rfl
    · let req: j9.ac0:= (.standard (.edge 0 1 3))
      have ok: req.ok plan.grid=true:= by decide
      obtain ⟨l,hl,sat⟩ := req.holds entry inputs.shape ok
      have incl : ∀ l ∈ req.clause plan.grid,l ∈ f5 [3]:= by decide
      exact ⟨l,incl l hl,sat⟩
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ := List.mem_map.mp learned
    simp only [kL,Z8,Z7,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 (vF.refutes xW)
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abg
end
end
end
end

section
open aY.vQ renaming lateForbidden → KW, someRule → XV
open bF.dH renaming baseColor → QJ, low → KE
open cP.Rule renaming linkPos → zLP, noRainbow → zNR, matchPos → zMP, matchWitness → zMW, balanceCut → zBC

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace aY
def a0N (i: Fin N7.prem): vQ N7.plan :=
  ([
    XV (QJ 1 2),
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 10)),
    XV (KE (zLP 0 2 1)),
    XV (KE (zLP 1 1 0)),
    XV (KE (zLP 1 1 1)),
    XV (KE (zLP 1 1 2)),
    XV (KE (zLP 1 2 2)),
    XV (KE (zLP 2 2 2)),
    XV (KE (zLP 3 2 2)),
    XV (KE (zLP 4 2 2)),
    XV (KE (zLP 5 2 2)),
    XV (KE (zLP 6 2 2)),
    XV (KE (zLP 7 0 2)),
    XV (KE (zLP 7 2 2)),
    XV (KE (zLP 7 5 2)),
    XV (KE (zLP 8 0 2)),
    XV (KE (zLP 8 2 2)),
    XV (KE (zLP 8 5 1)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 0 1)),
    XV (KE (zLP 9 1 1)),
    XV (KE (zLP 9 1 2)),
    XV (KE (zLP 9 2 2)),
    XV (KE (zLP 9 3 1)),
    XV (KE (zLP 9 4 1)),
    XV (KE (zLP 9 5 2)),
    XV (KE (.project 10)),
    XV (KE (zLP 10 0 1)),
    XV (KE (zLP 10 3 0)),
    XV (KE (zLP 10 4 2)),
    XV (KE (zLP 10 5 2)),
    XV (KE (zLP 11 0 2)),
    XV (KE (zLP 11 5 1)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 0 2)),
    XV (KE (zLP 12 2 2)),
    XV (KE (zLP 12 3 0)),
    XV (KE (zLP 12 5 1)),
    XV (KE (zLP 13 0 0)),
    XV (KE (zLP 13 2 0)),
    XV (KE (zLP 13 5 0)),
    XV (KE (zLP 14 0 0)),
    XV (KE (zLP 14 2 0)),
    XV (KE (zLP 14 5 1)),
    XV (KE (zLP 15 2 1)),
    XV (KE (zLP 15 5 0)),
    XV (KE (zLP 16 0 0)),
    XV (KE (zLP 16 2 2)),
    XV (KE (zLP 16 5 0)),
    XV (KE (.project 17)),
    XV (KE (zLP 17 0 1)),
    XV (KE (zLP 17 1 2)),
    XV (KE (zLP 17 2 0)),
    XV (KE (zLP 17 3 2)),
    XV (KE (zLP 17 4 2)),
    XV (KE (zLP 17 5 0)),
    XV (KE (zLP 18 0 0)),
    XV (KE (zLP 18 2 2)),
    XV (KE (zLP 18 5 1)),
    XV (KE (zLP 19 2 2)),
    XV (KE (zLP 19 5 1)),
    XV (KE (zLP 20 2 1)),
    XV (KE (zLP 21 2 2)),
    KW 2 [0,5,6,7],
    KW 2 [2,5,6,7],
    KW 2 [3,5,6,7],
    KW 2 [5,6,7,8],
    XV (KE (zNR 0 1 0 13)),
    XV (KE (zNR 0 1 0 14)),
    XV (KE (zNR 0 1 2 8)),
    XV (KE (zNR 0 1 3 8)),
    XV (KE (zNR 0 1 10 4)),
    XV (KE (zNR 0 1 13 0)),
    XV (KE (zNR 0 1 14 0)),
    XV (KE (zNR 0 2 0 13)),
    XV (KE (zNR 0 2 9 7)),
    XV (KE (zNR 1 2 0 9)),
    XV (KE (zNR 1 2 0 10)),
    XV (KE (zNR 1 2 0 11)),
    XV (KE (zNR 1 2 1 7)),
    XV (KE (zNR 1 2 4 5)),
    XV (KE (zNR 1 2 8 1)),
    .lateTwo ⟨9,by decide⟩ ⟨10,by decide⟩ 0 1,
    .lateTwo ⟨9,by decide⟩ ⟨10,by decide⟩ 0 2,
    .lateTwo ⟨9,by decide⟩ ⟨12,by decide⟩ 1 4,
    .lateTwo ⟨9,by decide⟩ ⟨15,by decide⟩ 1 0,
    .lateTwo ⟨9,by decide⟩ ⟨17,by decide⟩ 1 2,
    .lateTwo ⟨9,by decide⟩ ⟨19,by decide⟩ 1 0,
    XV (KE (zMP 1 1 0)),
    XV (KE (zMW 0 0 2)),
    XV (KE (zMW 0 1 0)),
    XV (KE (zMW 0 1 2)),
    XV (KE (zMW 0 1 5)),
    XV (KE (zMW 0 2 0)),
    XV (KE (zMP 12 0 0)),
    XV (KE (zMP 12 1 0)),
    XV (KE (zMW 0 2 5)),
    XV (KE (zMW 0 3 0)),
    XV (KE (zMW 0 3 2)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zMW 0 4 0)),
    XV (KE (zMW 0 4 2)),
    XV (KE (zMW 0 4 5)),
    XV (KE (zMW 0 5 2)),
    XV (KE (zBC 0 30 30 0 1)),
    XV (KE (zBC 0 59 59 2 0)),
    XV (KE (zBC 0 59 59 2 1))
  ]: List (vQ N7.plan))[i.val]?.getD (XV (QJ 0 0))
def Fo (i: Fin DG.prem): vQ DG.plan :=
  ([
    XV (QJ 2 2),
    XV (KE (.anchor 0 1 4)),
    XV (KE (.anchor 0 1 6)),
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (zLP 0 4 1)),
    XV (KE (zLP 0 5 0)),
    XV (KE (.project 1)),
    XV (KE (zLP 1 3 0)),
    XV (KE (zLP 1 4 0)),
    XV (KE (zLP 1 5 0)),
    XV (KE (zLP 2 2 0)),
    XV (KE (zLP 2 2 1)),
    XV (KE (zLP 2 2 2)),
    XV (KE (zLP 2 5 2)),
    XV (KE (zLP 3 4 2)),
    XV (KE (zLP 3 5 1)),
    XV (KE (zLP 4 5 1)),
    XV (KE (.project 5)),
    XV (KE (zLP 5 2 2)),
    XV (KE (zLP 5 3 1)),
    XV (KE (zLP 5 4 1)),
    XV (KE (zLP 5 5 0)),
    XV (KE (zLP 6 0 1)),
    XV (KE (zLP 6 2 1)),
    XV (KE (zLP 6 3 0)),
    XV (KE (zLP 6 4 0)),
    XV (KE (zLP 6 4 2)),
    XV (KE (zLP 6 5 0)),
    XV (KE (.project 7)),
    XV (KE (zLP 7 1 2)),
    XV (KE (zLP 7 3 0)),
    XV (KE (zLP 7 4 1)),
    XV (KE (zLP 7 5 1)),
    XV (KE (zLP 8 1 1)),
    XV (KE (zLP 8 4 2)),
    XV (KE (zLP 8 5 0)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 3 1)),
    XV (KE (zLP 9 4 0)),
    XV (KE (zLP 9 5 2)),
    XV (KE (zLP 10 1 2)),
    XV (KE (zLP 10 4 2)),
    XV (KE (zLP 10 5 1)),
    XV (KE (zLP 11 1 2)),
    XV (KE (zLP 11 5 1)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 1 0)),
    XV (KE (zLP 12 2 1)),
    XV (KE (zLP 12 3 2)),
    XV (KE (zLP 12 4 0)),
    XV (KE (zLP 12 5 0)),
    XV (KE (zLP 12 5 1)),
    XV (KE (zLP 12 5 2)),
    XV (KE (.project 13)),
    XV (KE (zLP 13 0 2)),
    XV (KE (zLP 13 1 0)),
    XV (KE (zLP 13 2 2)),
    XV (KE (zLP 13 3 1)),
    XV (KE (zLP 13 3 2)),
    XV (KE (zLP 13 4 0)),
    XV (KE (zLP 13 5 0)),
    XV (KE (zLP 13 5 1)),
    XV (KE (zLP 14 1 0)),
    XV (KE (zLP 14 4 1)),
    XV (KE (zLP 14 5 1)),
    XV (KE (zLP 15 1 1)),
    XV (KE (zLP 15 3 0)),
    XV (KE (zLP 15 4 1)),
    XV (KE (zLP 15 5 0)),
    XV (KE (.project 16)),
    XV (KE (zLP 16 0 0)),
    XV (KE (zLP 16 1 1)),
    XV (KE (zLP 16 2 0)),
    XV (KE (zLP 16 3 0)),
    XV (KE (zLP 16 4 1)),
    XV (KE (zLP 16 5 0)),
    XV (KE (zLP 17 1 1)),
    XV (KE (zLP 17 3 0)),
    XV (KE (zLP 17 5 0)),
    XV (KE (zLP 18 1 1)),
    XV (KE (zLP 18 3 0)),
    XV (KE (zLP 18 4 2)),
    XV (KE (zLP 18 5 0)),
    XV (KE (.project 19)),
    XV (KE (zLP 19 0 0)),
    XV (KE (zLP 19 1 1)),
    XV (KE (zLP 19 2 0)),
    XV (KE (zLP 19 3 0)),
    XV (KE (zLP 19 4 1)),
    XV (KE (zLP 19 5 0)),
    XV (KE (zLP 20 1 2)),
    XV (KE (zLP 20 3 1)),
    XV (KE (zLP 20 4 2)),
    XV (KE (zLP 20 5 1)),
    XV (KE (zLP 21 3 1)),
    XV (KE (zLP 21 5 1)),
    XV (KE (.project 22)),
    XV (KE (zLP 22 0 0)),
    XV (KE (zLP 22 1 1)),
    XV (KE (zLP 22 2 0)),
    XV (KE (zLP 22 3 0)),
    XV (KE (zLP 22 3 1)),
    XV (KE (zLP 22 4 0)),
    XV (KE (zLP 22 5 1)),
    XV (KE (.project 23)),
    XV (KE (zLP 23 0 0)),
    XV (KE (zLP 23 2 0)),
    XV (KE (zLP 23 3 0)),
    XV (KE (zLP 23 3 1)),
    XV (KE (zLP 23 3 2)),
    XV (KE (zLP 23 4 0)),
    XV (KE (zLP 24 3 1)),
    XV (KE (zLP 24 4 1)),
    KW 1 [1,2,3,6],
    KW 1 [4,6,8,11],
    KW 1 [1,8,10,11],
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 3 11)),
    XV (KE (zNR 0 1 7 4)),
    XV (KE (zNR 0 1 10 6)),
    XV (KE (zNR 0 1 11 3)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 13 0)),
    XV (KE (zNR 0 1 13 5)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 1 14)),
    XV (KE (zNR 0 2 2 8)),
    XV (KE (zNR 0 2 4 10)),
    XV (KE (zNR 0 2 6 10)),
    XV (KE (zNR 0 2 8 2)),
    XV (KE (zNR 0 2 11 3)),
    XV (KE (zNR 0 2 11 6)),
    XV (KE (zNR 0 2 13 0)),
    XV (KE (zNR 0 2 13 5)),
    XV (KE (zNR 0 2 13 7)),
    XV (KE (zNR 1 2 6 11)),
    XV (KE (zNR 1 2 9 8)),
    XV (KE (zNR 1 2 11 6)),
    XV (KE (zNR 1 2 13 10)),
    .lateTwo ⟨1,by decide⟩ ⟨23,by decide⟩ 0 3,
    .lateTwo ⟨1,by decide⟩ ⟨23,by decide⟩ 1 3,
    .lateTwo ⟨1,by decide⟩ ⟨23,by decide⟩ 2 3,
    .lateTwo ⟨1,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨2,by decide⟩ ⟨7,by decide⟩ 2 0,
    .lateTwo ⟨2,by decide⟩ ⟨12,by decide⟩ 2 0,
    .lateTwo ⟨2,by decide⟩ ⟨23,by decide⟩ 2 1,
    .lateTwo ⟨2,by decide⟩ ⟨23,by decide⟩ 2 5,
    .lateTwo ⟨2,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨4,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨5,by decide⟩ ⟨13,by decide⟩ 0 5,
    .lateTwo ⟨7,by decide⟩ ⟨23,by decide⟩ 2 3,
    .lateTwo ⟨9,by decide⟩ ⟨23,by decide⟩ 0 3,
    .lateTwo ⟨9,by decide⟩ ⟨23,by decide⟩ 1 3,
    .lateTwo ⟨9,by decide⟩ ⟨23,by decide⟩ 2 3,
    .lateTwo ⟨9,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨11,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨13,by decide⟩ ⟨24,by decide⟩ 0 5,
    .lateTwo ⟨14,by decide⟩ ⟨23,by decide⟩ 0 2,
    .lateTwo ⟨14,by decide⟩ ⟨23,by decide⟩ 3 2,
    .lateTwo ⟨17,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨19,by decide⟩ ⟨23,by decide⟩ 4 2,
    .lateTwo ⟨21,by decide⟩ ⟨23,by decide⟩ 1 3,
    .lateTwo ⟨21,by decide⟩ ⟨23,by decide⟩ 4 2,
    XV (KE (.colored 4)),
    XV (KE (zMP 5 1 0)),
    XV (KE (zMP 2 2 0)),
    XV (KE (zMW 0 0 5)),
    XV (KE (zMW 0 1 0)),
    XV (KE (zMW 0 1 2)),
    XV (KE (zMW 0 1 3)),
    XV (KE (zMW 0 1 4)),
    XV (KE (zMW 0 1 5)),
    XV (KE (zMW 0 2 1)),
    XV (KE (zMW 0 2 5)),
    XV (KE (zMW 0 3 0)),
    XV (KE (zMW 0 3 1)),
    XV (KE (zMW 0 3 3)),
    XV (KE (zMW 0 3 4)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zMW 0 4 1)),
    XV (KE (zMW 0 4 3)),
    XV (KE (zMW 0 4 4)),
    XV (KE (zMW 0 4 5)),
    XV (KE (zMW 0 5 3)),
    XV (KE (zMP 23 3 0)),
    XV (KE (zMW 0 5 4)),
    XV (KE (zMW 0 5 5)),
    XV (KE (zBC 0 2 2 0 1)),
    XV (KE (zBC 0 8 4 0 2)),
    XV (KE (zBC 0 56 7 0 2)),
    XV (KE (zBC 0 29 29 5 3))
  ]: List (vQ DG.plan))[i.val]?.getD (XV (QJ 0 0))
def Nl (i: Fin Jy.prem): vQ Jy.plan :=
  ([
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (zLP 0 5 0)),
    XV (KE (zLP 1 2 0)),
    XV (KE (zLP 1 2 1)),
    XV (KE (zLP 1 2 2)),
    XV (KE (zLP 1 5 2)),
    XV (KE (zLP 2 5 1)),
    XV (KE (zLP 3 5 1)),
    XV (KE (zLP 4 5 0)),
    XV (KE (zLP 5 0 1)),
    XV (KE (zLP 5 2 1)),
    XV (KE (zLP 5 5 0)),
    XV (KE (zLP 6 0 1)),
    XV (KE (zLP 6 2 1)),
    XV (KE (zLP 6 5 2)),
    XV (KE (zLP 7 5 1)),
    XV (KE (zLP 8 0 2)),
    XV (KE (zLP 8 5 0)),
    XV (KE (zLP 9 5 2)),
    XV (KE (zLP 10 0 2)),
    XV (KE (zLP 10 3 1)),
    XV (KE (zLP 10 5 1)),
    XV (KE (zLP 11 3 1)),
    XV (KE (zLP 11 4 0)),
    XV (KE (zLP 11 5 2)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 0 2)),
    XV (KE (zLP 12 1 0)),
    XV (KE (zLP 12 2 2)),
    XV (KE (zLP 12 3 1)),
    XV (KE (zLP 12 3 2)),
    XV (KE (zLP 12 4 0)),
    XV (KE (zLP 12 5 1)),
    XV (KE (zLP 13 4 1)),
    XV (KE (zLP 13 5 1)),
    XV (KE (zLP 14 0 0)),
    XV (KE (zLP 14 2 0)),
    XV (KE (zLP 14 3 0)),
    XV (KE (zLP 14 4 1)),
    XV (KE (zLP 14 5 0)),
    XV (KE (zLP 15 0 0)),
    XV (KE (zLP 15 2 0)),
    XV (KE (zLP 15 3 0)),
    XV (KE (zLP 15 4 1)),
    XV (KE (zLP 15 5 0)),
    XV (KE (zLP 16 2 0)),
    XV (KE (zLP 16 3 0)),
    XV (KE (zLP 16 5 0)),
    XV (KE (zLP 17 0 0)),
    XV (KE (zLP 17 2 0)),
    XV (KE (zLP 17 3 0)),
    XV (KE (zLP 17 4 2)),
    XV (KE (zLP 17 5 0)),
    XV (KE (zLP 18 0 0)),
    XV (KE (zLP 18 2 0)),
    XV (KE (zLP 18 3 0)),
    XV (KE (zLP 18 5 0)),
    XV (KE (zLP 19 0 0)),
    XV (KE (zLP 19 2 0)),
    XV (KE (zLP 19 3 1)),
    XV (KE (zLP 19 4 2)),
    XV (KE (zLP 19 5 1)),
    XV (KE (zLP 20 2 0)),
    XV (KE (zLP 20 3 1)),
    XV (KE (zLP 20 5 1)),
    XV (KE (zLP 21 3 0)),
    XV (KE (zLP 21 4 0)),
    XV (KE (.project 22)),
    XV (KE (zLP 22 0 0)),
    XV (KE (zLP 22 2 0)),
    XV (KE (zLP 22 2 1)),
    XV (KE (zLP 22 3 0)),
    XV (KE (zLP 22 3 1)),
    XV (KE (zLP 22 3 2)),
    XV (KE (zLP 22 4 0)),
    XV (KE (zLP 23 3 1)),
    XV (KE (zLP 23 4 1)),
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 3 11)),
    XV (KE (zNR 0 1 10 6)),
    XV (KE (zNR 0 1 11 3)),
    XV (KE (zNR 0 1 11 6)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 13 0)),
    XV (KE (zNR 0 1 13 5)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 1 14)),
    XV (KE (zNR 0 2 4 10)),
    XV (KE (zNR 0 2 6 10)),
    XV (KE (zNR 0 2 8 2)),
    XV (KE (zNR 0 2 11 3)),
    XV (KE (zNR 0 2 11 6)),
    XV (KE (zNR 0 2 13 0)),
    XV (KE (zNR 0 2 13 3)),
    XV (KE (zNR 0 2 13 5)),
    XV (KE (zNR 1 2 6 11)),
    XV (KE (zNR 1 2 9 8)),
    XV (KE (zNR 1 2 13 10)),
    .lateTwo ⟨1,by decide⟩ ⟨7,by decide⟩ 2 0,
    .lateTwo ⟨1,by decide⟩ ⟨22,by decide⟩ 2 1,
    .lateTwo ⟨1,by decide⟩ ⟨22,by decide⟩ 2 5,
    .lateTwo ⟨7,by decide⟩ ⟨22,by decide⟩ 2 3,
    .lateTwo ⟨8,by decide⟩ ⟨22,by decide⟩ 2 3,
    .lateTwo ⟨8,by decide⟩ ⟨22,by decide⟩ 3 2,
    .lateTwo ⟨8,by decide⟩ ⟨22,by decide⟩ 4 2,
    .lateTwo ⟨9,by decide⟩ ⟨22,by decide⟩ 0 3,
    .lateTwo ⟨9,by decide⟩ ⟨22,by decide⟩ 2 3,
    .lateTwo ⟨9,by decide⟩ ⟨22,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨22,by decide⟩ 4 2,
    .lateTwo ⟨10,by decide⟩ ⟨12,by decide⟩ 2 5,
    .lateTwo ⟨10,by decide⟩ ⟨22,by decide⟩ 4 2,
    .lateTwo ⟨13,by decide⟩ ⟨22,by decide⟩ 3 2,
    .lateTwo ⟨16,by decide⟩ ⟨22,by decide⟩ 0 3,
    .lateTwo ⟨16,by decide⟩ ⟨22,by decide⟩ 4 2,
    .lateTwo ⟨18,by decide⟩ ⟨22,by decide⟩ 4 2,
    .lateTwo ⟨20,by decide⟩ ⟨22,by decide⟩ 0 3,
    .lateTwo ⟨20,by decide⟩ ⟨22,by decide⟩ 4 2,
    XV (KE (zMP 1 2 0)),
    XV (KE (zMW 0 0 5)),
    XV (KE (zMW 0 1 0)),
    XV (KE (zMW 0 1 2)),
    XV (KE (zMW 0 1 5)),
    XV (KE (zMW 0 2 0)),
    XV (KE (zMW 0 2 2)),
    XV (KE (zMW 0 2 3)),
    XV (KE (zMW 0 2 4)),
    XV (KE (zMW 0 2 5)),
    XV (KE (zMW 0 3 3)),
    XV (KE (zMW 0 3 4)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zMW 0 4 0)),
    XV (KE (zMW 0 4 2)),
    XV (KE (zMW 0 4 3)),
    XV (KE (zMW 0 4 4)),
    XV (KE (zMW 0 4 5)),
    XV (KE (zMW 0 5 3)),
    XV (KE (zMP 22 3 0)),
    XV (KE (zMW 0 5 4)),
    XV (KE (zBC 0 22 26 5 3)),
    XV (KE (zBC 0 60 39 0 2)),
    XV (KE (zBC 0 31 31 5 3))
  ]: List (vQ Jy.plan))[i.val]?.getD (XV (QJ 0 0))
def ai8 (i: Fin a3e.prem): vQ a3e.plan :=
  ([
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (.anchor 0 1 10)),
    XV (KE (zLP 1 1 0)),
    XV (KE (zLP 1 1 1)),
    XV (KE (zLP 1 1 2)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 0 1)),
    XV (KE (zLP 9 1 1)),
    XV (KE (zLP 9 1 2)),
    XV (KE (zLP 9 2 2)),
    XV (KE (zLP 9 3 1)),
    XV (KE (zLP 9 4 1)),
    XV (KE (zLP 9 5 2)),
    XV (KE (.project 11)),
    XV (KE (zLP 11 0 0)),
    XV (KE (zLP 11 1 1)),
    XV (KE (zLP 11 2 2)),
    XV (KE (zLP 11 3 0)),
    XV (KE (zLP 11 4 0)),
    XV (KE (zLP 11 5 1)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 0 0)),
    XV (KE (zLP 12 1 1)),
    XV (KE (zLP 12 2 2)),
    XV (KE (zLP 12 3 0)),
    XV (KE (zLP 12 4 0)),
    XV (KE (zLP 12 5 1)),
    XV (KE (.project 18)),
    XV (KE (zLP 18 0 0)),
    XV (KE (zLP 18 0 1)),
    XV (KE (zLP 18 1 1)),
    XV (KE (zLP 18 2 0)),
    XV (KE (zLP 18 3 2)),
    XV (KE (zLP 18 4 2)),
    XV (KE (zLP 18 5 0)),
    KW 1 [0,1,4,6],
    KW 1 [0,4,5,6],
    KW 1 [0,4,6,7],
    KW 1 [0,5,6,8],
    KW 1 [0,6,7,8],
    XV (KE (zNR 0 1 0 13)),
    XV (KE (zNR 0 1 0 14)),
    XV (KE (zNR 0 1 3 8)),
    XV (KE (zNR 0 1 10 4)),
    XV (KE (zNR 0 1 14 0)),
    XV (KE (zNR 0 2 0 10)),
    XV (KE (zNR 0 2 0 13)),
    XV (KE (zNR 0 2 1 7)),
    XV (KE (zNR 0 2 9 7)),
    XV (KE (zNR 0 2 10 6)),
    XV (KE (zNR 1 2 0 9))
  ]: List (vQ a3e.plan))[i.val]?.getD (XV (QJ 0 0))
end aY
end
section
namespace aY
open gX.Cover gX.lO nD
def cXy: List (Nat × Nat):= (ai0.flatMap fun r=> r.coeff.pairs) ++ axw
def aAt: List (Unit→ List cZ):= [(fun _=> ayb),(fun _=> aye),(fun _=> ayf),(fun _=> ayg),(fun _=> ayh),(fun _=> ayi),(fun _=> ayj),(fun _=> ayk),(fun _=> ayl),(fun _=> aym),(fun _=> anF),(fun _=> anG),(fun _=> anH),(fun _=> anI),(fun _=> anJ),(fun _=> anK),(fun _=> anL),(fun _=> anM),(fun _=> anN),(fun _=> anO),(fun _=> anP),(fun _=> anQ),(fun _=> anR),(fun _=> anS),(fun _=> anT),(fun _=> anU),(fun _=> anV),(fun _=> anW),(fun _=> anX),(fun _=> anY),(fun _=> anZ),(fun _=> ao0),(fun _=> ao1),(fun _=> ao2),(fun _=> ao3),(fun _=> ao4),(fun _=> ao5),(fun _=> ao6),(fun _=> ao7),(fun _=> ao8),(fun _=> ao9),(fun _=> aoa),(fun _=> aob),(fun _=> aoc),(fun _=> aod),(fun _=> aoe),(fun _=> aof),(fun _=> aog),(fun _=> aoh),(fun _=> aoi),(fun _=> aoj),(fun _=> aok),(fun _=> aol),(fun _=> aom),(fun _=> aon),(fun _=> aoo),(fun _=> aoq),(fun _=> aor),(fun _=> aos),(fun _=> aot),(fun _=> aou),(fun _=> aov),(fun _=> aow),(fun _=> aox),(fun _=> aoy),(fun _=> aoz),(fun _=> aoA),(fun _=> aoB),(fun _=> aoC),(fun _=> aoD),(fun _=> aoE),(fun _=> aoF),(fun _=> aoG),(fun _=> aoH),(fun _=> aoI),(fun _=> aoJ),(fun _=> aoK),(fun _=> aoL),(fun _=> aoM),(fun _=> aoN),(fun _=> aoO),(fun _=> aoP),(fun _=> aoQ),(fun _=> aoR),(fun _=> aoS),(fun _=> aoT)]
lemma dPr: (aAt.map (fun p=> p ())).flatten= ai0:= by
  simp only [aAt,ai0,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
def eAf: List (Nat × List (Nat × Nat × Nat)):= [
  (3,(aV.triples 12 7 3 8 0x73e619cf5868a543929896c8043b200960386190d382)),(7,(aV.triples 10 7 3 14 0xf501a538963390e31f9231f0a31f8a31e92aad864a18a0a1926750ac709263b8263582)),(11,[(2198,32,3),(150,38,7)]),(19,[(1294,31,6),(270,38,6)]),(26,[(7,76,0),(16391,83,1)]),(34,(aV.triples 12 6 3 5 0xffc4a5fe29783109411949f552)),(35,(aV.triples 12 7 3 30 0x5361694d45ad24169c134a304b4bbfc4aefe12b3fc52cfd14bb91c22ad6182b986c8225b2014ac8143b200d267e32b9e552a32a1a8b706a2a31a0a54662a5298a4d2c2630a08542e1ea0987702a0e21a03506)),(39,(aV.triples 10 7 3 8 0x7245a31f4a31ed2700d25014ac35c20192a018b2)),(42,(aV.triples 15 7 3 14 0x1cd18a5a1c843d0c421b7f3109bf1885d30896686463342312920918490488648046124022181b118d4508ca)),(43,(aV.triples 12 7 3 15 0x5585ab35149cdc52924168bc8432ce12b210d288625a214d2885169a1c4a686219208ca48230a8a8c6)),(50,(aV.triples 15 7 3 14 0x24d189561c443b0c221a7f31093f188593050e0862a304231491f8a848fc50647c2a123e141b9a0a8d050552)),(51,(aV.triples 12 7 3 15 0x5545ab3612a4dc4ab241693c443cc914b2114a285438a194a28616821c520854191f55247d50a0a546)),(67,[(178,28,6),(298,29,3)]),(71,(aV.triples 10 7 3 8 0x33dc2d305aeb6d2cb74ac754ac752ac74d2c74b2)),(90,(aV.triples 15 7 3 10 0x1d3808ee9804774a031aa5009d49804664806332401189200cfc80057a40027)),(99,(aV.triples 10 7 3 8 0xd245ad112ad10b2f02d2d034aa7d4aa7cd2e35c2)),(131,(aV.triples 12 7 3 6 0x93c619cf9860ad41baa586a9843a2150e)),(138,(aV.triples 15 6 3 6 0x934806504886504406504006a54086c4c007)),(146,(aV.triples 15 6 3 10 0xf44506f44406f44106f44006d04806d04007d0050e6a050665010e848007)),(150,(aV.triples 15 7 3 15 0x1a8001cca800de24106f10087487001ca88204544002c74085525040f90001748010384200180d0428068014030003)),(162,(aV.triples 15 6 3 9 0x7bc8437a894a9788ca70c84a708c4a504c42500c4250084acd8843)),(163,(aV.triples 12 7 3 16 0x73e619cf1c2ede10d2b5420ad5182b506ea961aa994aaa5439a18c268052920c4a482329208c648212b1b886)),(170,(aV.triples 15 7 3 39 0x79f01a9a19884d0c8426864033423129a1108c904886482423241111920818c9040c2482025241011d20808c9040424820132402018a0808745484aa2a221515101a8a814d450c42a2846151421290a9086854443428443214210d0a10858488c642603321301888980c644c027c0a225305230802119500c8c6)),(178,(aV.triples 15 7 3 44 0x114425789049ac400c6e2440671062128915194480cca240625120252890099440a8c604c42302421181110abf888c9c44430e2021c6f009fa88a85d44506ea20a1751011ba8808590c806c80013e41211b208895904047c80625640252b20108790050ec80221e400529940a84ca050623a0a3314011d8a9094c5484362a0a531501aa090086c4c063)),(202,(aV.triples 15 6 3 14 0x5940a212c0665140273040c63040466f40a64ec02a2ec0622ec0228dc02624c04762c06ac24063c24023)),(210,(aV.triples 15 7 3 22 0x3c480cd1e40268f0013b650088a88245904047c7603563b018e1a80c549c126e46013d23008e8f808cc5004762a0a300e00ac06825403402a01809500c008c850246028063)),(259,(aV.triples 12 7 3 6 0x93c619cf5862ae21baa986698258a1896)),(266,(aV.triples 15 6 3 10 0x34c88634c80634c08634c006d04406d04007d008964a0886650096250007)),(270,(aV.triples 15 7 3 15 0xa8001c4a800de24086f1004b287001ea88105544002c74049725020f10002688008304200180d0248068024030003)),(274,(aV.triples 15 6 3 6 0xf2c4064fc5064fc8064fc006854106844007)),(290,(aV.triples 15 6 3 9 0x5bc4435a84d2b7855210c452108c524fcc424f8c424f8452ad8443)),(291,(aV.triples 12 7 3 16 0x73d619cf1c22e110dab8c22ae318ab886eaa619a94d26a625821542c7c3491fc5247d5491f54647d14a9b506)),(298,(aV.triples 15 7 3 44 0x514229789029ac400c6e2480671062128923194480cca24062512029289009944118c204c42102221081210a3f908d1c48436e2021c6f009ca9918454c8862a60611530118a9808590c406c80013e41111b2090a5904047c80629640134b200887900896c80421e4003491411848a088643a063314011d8a88a4c5444362a06931501c88a0086c4c063)),(306,(aV.triples 15 7 3 39 0x69f01c821988410c442086203042314821088c8fc50647e22323f21191f828c8fc14247e02923f011d1f808c8fc04247e01323e10181f808705445282a421415201a0a824d050c428282a1414114a89888744c843a24283512110e890885c44066e22031511018e88804f040546a0a429205150b810aa4c0c546)),(330,(aV.triples 15 7 3 22 0x3c480ccde40266f0013b65008aa88145904047c7603963b018f1a80c589c0a6c46013c23008d8f808cc5004762a06300e00cc06816403403201801180c02cb050146028063)),(338,(aV.triples 15 6 3 14 0x394122f240663140270fc1460fc0464f41264e4032edc062edc0226dc026a44047224063224023024072)),(386,[(16391,0,5),(7,44,3)]),(390,(aV.triples 15 7 3 8 0xf12003858000f16000f8ac103c56041b00040d800106804003)),(394,(aV.triples 15 6 3 9 0x34c80634c40634c0063488862a0007c54086c54007654886650806)),(402,(aV.triples 15 6 3 9 0xf44406f44806f44006f40506e98007c54106c54007654506650406)),(450,(aV.triples 15 6 3 10 0x9d40237d0023d60027f580638b40272ac0478000474040634001234000a3)),(546,[(3138,34,4),(3074,37,1)]),(642,[(19458,39,3),(18435,55,0)]),(650,(aV.triples 15 6 3 11 0xda4c02da4802924806924803f14406a64403a64402a64006664003464007464002)),(658,(aV.triples 15 7 3 12 0x11e40308f101847800e23c00611c003b8d200ec51007dec802cf660167b100f3d88055e8403)),(714,(aV.triples 15 6 3 11 0x3b4042f14027e64063e6402666406266404666404346406685c022644047e3c023)),(722,(aV.triples 15 7 3 12 0xf46031ea3008f4b8044238027b0601337a008d3d804fde0063cf203125d011b97808f8b8047)),(770,[(19458,39,2),(17411,54,2)]),(778,(aV.triples 15 7 3 12 0x11e20308f201847800e23c00611c003a8d100cc60807df4c02efa401f7d200b3e8804df0803)),(786,(aV.triples 15 6 3 11 0x9a4c029a4402b1c406b1c403714806264003c5c007c5c002a5c803a5c802a5c006)),(842,(aV.triples 15 7 3 12 0x34a0318a5008f4b8044238027b0601317c008c3e804e5e80630f603125d011a97808f0b8047)),(850,(aV.triples 15 6 3 11 0x1b4042714027864063864026264062264046264043c5c06665c02244404763c023)),(898,(aV.triples 15 7 3 10 0x5098059d4803cea201d75000eb918045684030b4401f58001f2b0007804007)),(906,(aV.triples 15 7 3 15 0x5a1100c47900c23c40611e00388f001847000e630403b14401c8a300a45100d2288026ba20155b200a2d9804d6c803)),(914,(aV.triples 15 7 3 15 0x6a1200c47880c23c80611e00388f001847000e63040311860108c10184608056288038ba40155b300a2d880496c403)),(1026,[(914,70,4)]),(1027,(aV.triples 12 7 3 6 0xb1aa4ac638ab18e4ac630a508a4a8e382)),(1030,[(306,4,5),(402,29,6),(914,70,4)]),(1058,[(2690,15,0),(2706,66,1)]),(1059,[(2690,52,1),(2706,70,5),(1794,74,5)]),(1090,[(306,29,0)]),(1091,(aV.triples 9 7 3 7 0x1e10c8bf198732307665c5488069500cb2)),(1094,[(306,6,2)]),(1106,(aV.triples 15 7 3 10 0x1d58255a9002b714095576008cbb8047978033e7409920b048a840247420122)),(1114,[(43,6,6),(51,75,7),(16419,75,7),(35,82,3)]),(1234,(aV.triples 15 7 3 10 0x3c380459a812227a011e3a008d13024649c122c1801580d04a806805403012a)),(1286,(aV.triples 15 7 3 18 0x448165d841038a0059450024b9d80460e8132468011f2a028f9501060ac083c480c971f000e0d8125c50123418019a0b00c9058025420032)),(1294,(aV.triples 15 7 3 20 0x3560095a900cbc381079bc023aa2051551020aa88045544002c7604963b000e130146c98003c4001960c020d8600660340b201805900c0248060046428013)),(1346,(aV.triples 15 7 3 10 0x4481651400b2e7409903b00c81d8047ce0023258051a0c048e840067420032)),(1350,(aV.triples 15 7 3 10 0x3c30164194032e74019f3a008c1d8047ce0132e54051a2702cb0e0065420123)),(1362,(aV.triples 15 6 3 11 0x99c122998122b94022eec023ee80320ec032a20123a20033a20022620023e08132)),(1414,(aV.triples 15 5 3 10 0x2da011cb41037680062c008f54051ea808360810680048d00081a00003)),(1794,(aV.triples 15 7 3 10 0x510847e8440312e60156d200d349004588823a88011a36208a94804608c003)),(1798,[(16387,18,3),(16419,34,6),(35,36,2)]),(1802,(aV.triples 15 7 3 6 0x2508044a84803b14411d8a200d3e1045174802)),(2050,[(906,69,6)]),(2051,(aV.triples 11 7 3 6 0x3c5e15e2b92f15c578aa484261507382)),(2054,[(170,5,5),(394,29,6),(906,69,6)]),(2082,[(1794,15,1),(1802,65,7)]),(2083,[(1794,52,0),(1802,69,7),(2690,74,7)]),(2114,[(170,29,5)]),(2115,(aV.triples 9 7 3 7 0x218a83f15e70a3a755405a88069500cb2)),(2118,[(170,6,5)]),(2122,(aV.triples 15 7 3 10 0x1558165a90033314059676008d3b804618002b07805570b028a8501474280a2)),(2138,[(51,6,3),(43,75,7),(16419,75,7),(35,82,3)]),(2182,(aV.triples 15 7 3 18 0x4482559840836a009535004281e80474e80aa26801182c048c160207ca410304c0c5321000e8d82140580a3a18015f0b00ab85801542802a)),(2198,(aV.triples 15 7 3 20 0x3560054a900abc382075bc0232a20911510408a88044544002c7608563b000d130246498003e4001560c00ad86020603412a01809500c042806004782800b)),(2242,(aV.triples 15 7 3 10 0x448254d4012a07805553b00aa9d80470e8023458091d0c028e85005742802a)),(2246,(aV.triples 15 7 3 10 0x3c30255d8c02a07801583c008e9d80470e80aa058091c2704ab8e00554280a3)),(2250,(aV.triples 15 6 3 11 0xf940a2f900a29940220f40230f002aaec02aa280a3a2802ba28022e200230100aa)),(2378,(aV.triples 15 7 3 10 0x3c38045da80a227a011e3a008e130146c9c0a261801980d02c80680640300b2)),(2438,(aV.triples 15 5 3 10 0x2da011cb4083768007ea008f54091ea810360820680000d00051a00083)),(2690,(aV.triples 15 7 3 10 0x151104668c80332e60116f100db4880418842308c011936108b14804648c003)),(2694,[(16387,18,4),(16419,35,1),(35,36,5)]),(2706,(aV.triples 15 7 3 6 0x1d0804468440331821198c100e3d0844d74402)),(3074,[(546,18,0),(898,57,6),(906,69,6),(914,70,4)]),(3138,(aV.triples 10 7 3 10 0x1112a110b24ec2a2ec32078aae7532a1e2221822a14a2a1122)),(3146,(aV.triples 15 7 3 16 0xf4e0195a400ced200659dc023cee011676008d3b00449840b22c201570d028a8601554300a2a18015d0c00a80601654280a3)),(3154,(aV.triples 15 7 3 16 0xf4e0154a400ae5200555dc023aee011576008cbb004498412aebe01940d0489060264830122418019a0c00c8060255420123)),(16386,(aV.triples 12 6 3 6 0x48515a33128a2874504382912c14096)),(16387,(aV.triples 12 7 3 16 0x73c618ba3828ae61a2b586e9ea1b2770629ea0827702498258a688609843b25506290a2ba331262a2598a50e)),(16390,(aV.triples 15 7 3 18 0x1ca012ca5010e31c1c918e0c28c7071463829231e18518f0a4aa4051492031265608522b024813031409810ac480c9624024a850115420112)),(16391,(aV.triples 10 7 3 18 0xb3f8253d829301a31f9231f0a31f8a31e92f118670c9630d0e0928ac8f12279922798a8748ae71120190a01892)),(16394,[(18566,1,0),(2182,32,5),(16518,32,5),(150,32,6),(2198,78,5)]),(16402,[(17670,0,7),(1286,32,0),(16646,32,0),(270,32,6),(1294,78,5)]),(16418,(aV.triples 15 7 3 23 0x5a20d2ad105a4a2094a51026977e312b3f18a51f434a8fa16935e15492f119457814a2bc06963d310a9e05950f03528643853322a4a140a1c0a089662a0a5315034b890195840152)),(16419,(aV.triples 12 7 3 34 0x1561685545ab2cd29cb2d2f2416bbfc4acff149bf84a4fd1483a1c28e5439b9896caa61b2a5862aaa082a702a9434a2514a08cb2aa235287c3289f152c2a52b0a4d2a2a32a8a88682954a0a50642a3190a8c2a2551a89542222a1b07706)),(16422,(aV.triples 15 7 3 18 0xc7869463c2d2f0c09578602c9c001a4a0014aaf81a557c0b4ab082955840d2c901653480d480682540340b2a1405550804c9830194818152)),(16423,(aV.triples 10 7 3 14 0x7305a9074a506d2ed12aed0b2aa9c2a9cd289d4a670aa07132022ca81f5241cca21d52)),(16426,(aV.triples 15 7 3 18 0x1ce112c270c52d1e44348f23193318955888c6c80269640034aa098855040a6a8044303503190a11948508c242a061014032b83918441c0d2)),(16434,(aV.triples 15 7 3 18 0x24e0a1c270c4ab1e28338f15183318a5988546c804a56400528209884104126080283733051a890aa5448542a260a1012054b038a8441c14a)),(16450,(aV.triples 15 6 3 8 0xba82ca9a835209812ac900b203412a0340b2a280aaa20132)),(16451,(aV.triples 10 6 3 6 0x3f0955e0b232595e3d4a0a5541132)),(16454,(aV.triples 15 7 3 18 0x3c78695e3c2d22901657460d4a9a01a4cd014a25c1a512e0b481302558900b201e09500f02c80682940340d2a1405540a032a840265020152)),(16455,(aV.triples 10 7 3 14 0xd305a2bad20bb4a4a9c268eca48f52670ca071520194a0192a018d2018b2a14aaa1132)),(16458,(aV.triples 15 7 3 6 0x354814de180b2a8206300d02cb8581454280aa)),(16466,(aV.triples 15 7 3 6 0x354824de1812a0820a300d04a9058245420132)),(16482,(aV.triples 15 7 3 18 0xc882542440b2f0c09578602cac006952002d2af21a55790b48a40595d1835287005513804ca0f02948780d262a0a5315034b890195840152)),(16483,(aV.triples 10 7 3 14 0x73dc25345a92f4a52ed2c92ca6935287cca27d52a712aa70b2670aa071326294a628d2)),(16486,(aV.triples 15 7 3 14 0x1d481a4aa414af100a5788034bc30255e180b2ed209576902c824059591835287005513804c88d0194068152)),(16490,(aV.triples 15 7 3 10 0x353814d29c0c6a82061440032b1d81658e80b2a6005533102898a01a4c540d2)),(16498,(aV.triples 15 7 3 10 0x2d3824ca9c1460820a173e054b1d82558e812a86009923104898a0294c5414a)),(16514,[(270,20,4),(1294,20,4)]),(16515,(aV.triples 12 7 3 7 0x24f58651143b33886ea861aaa9868a94182910e)),(16518,[(16394,5,7),(266,19,0),(16650,29,6),(138,30,0),(394,30,1),(270,68,7)]),(16530,(aV.triples 15 6 3 8 0x960506d0010ed04806d04406acc00665410665050e214506)),(16546,(aV.triples 15 7 3 13 0x1e6c44a8bc46505e032b2e80d514894aa86425542312aa0809550084a282621428143a140294c5414a)),(16550,(aV.triples 15 7 3 9 0x27c04a33603578804aa448255d4814a4960a503c02a90b0195c2c02a)),(16562,(aV.triples 15 7 3 31 0x69c2129c40a84e205063120931813108c0908460444230220357f211abf888ddd40628de0333672129b31894d48546ea20a3751050b21808d90c806c804a5640052b208095904042c82013640143b208295854546c2a2a1615141b0a8894c5406a)),(16578,[(170,5,5),(16490,5,7),(298,19,0),(16682,19,0),(16426,29,5)]),(16582,(aV.triples 15 7 3 9 0x1e6406a4b009563a052a95805409c12a01a0a570b012a8501550280ca)),(16594,(aV.triples 15 7 3 12 0x532033567009b20828d904046c7609163a04ab1d80d58ec062c76011225049806825501402a)),(16642,[(150,20,0),(2198,20,0)]),(16643,(aV.triples 12 7 3 7 0x24f98651225bb3506ea861aaa5866aa21b28096)),(16646,[(16402,5,2),(146,18,6),(16530,29,6),(274,29,7),(402,30,1),(150,68,7)]),(16650,(aV.triples 15 6 3 8 0xb60886d00096d04406d04806ccc006650896654086214886)),(16674,(aV.triples 15 7 3 13 0x1a6c852abc2a975c054aae80e49484d248622924231482080a410045207e62102822581401a4c540d2)),(16678,(aV.triples 15 7 3 9 0x27c05213603978802ca4481659480d269606973a04c88b02a482c032)),(16682,(aV.triples 15 7 3 31 0x79c1149c41184e20886312053081310840888420484210240347f111a3f908c1dc0628de0333671149b318a55488c62a6063153030b21808d90c406c82029641010b20804d900896c80269640034b2081a58548c6c2a461615221b0a90a4c54072)),(16706,[(306,4,5),(16498,5,2),(178,18,6),(16562,18,6),(16434,29,0)]),(16710,(aV.triples 15 7 3 9 0x16640722b005963a034a1580658940b201a06920b014a840265020152)),(16714,(aV.triples 15 7 3 12 0x332033567009b20808d9040c6c7603963b018b1d80458ec0a2c740591250298068165014032)),(16930,[(19458,35,4),(19522,52,5)]),(17026,[(19458,58,1)]),(17042,(aV.triples 15 7 2 6 0x23c80623c40623c006e34802a34402d74c02)),(17106,[(16482,65,0),(16418,65,6),(16422,71,0),(16454,71,2)]),(17154,[(19458,58,1)]),(17162,(aV.triples 15 7 3 6 0x47880c23c80611e00338d2009468805174c02)),(17226,[(16482,65,0),(16418,65,6),(16422,71,0),(16454,71,2)]),(17410,(aV.triples 15 7 3 10 0x3468525a3430ab081853840a49310625180a82a901450300e491715248b838a)),(17411,(aV.triples 12 7 3 11 0x24a702d18c29c22924e8e0bb6a826d8c0aa428a264e2b98a92e58e480c312)),(17414,(aV.triples 15 7 3 22 0xc7861463839231c18518f0a48c7071463829211005907902c81e015409818ac480c9624024b0f022406031202014500f04a807025483013201a08500c042806812542808a)),(17474,(aV.triples 15 6 3 6 0x1e40b21e00b2fdc12afd812a0f00aa430132)),(17475,(aV.triples 9 7 3 6 0x3c219172b22d6458ecaa9d5503b32)),(17478,[(306,4,5),(170,5,5),(298,6,0),(16682,59,3),(178,59,4),(16562,59,4)]),(17482,[(170,3,0),(178,6,0),(16562,30,1),(16546,83,0)]),(17490,[(290,6,2),(16674,6,4),(298,29,6),(306,29,7),(16682,48,2)]),(17670,(aV.triples 15 7 3 10 0x14880644f40b2c740c962402cb120125420132a1008950800c8828124004012)),(17730,[(306,1,1),(50,4,5),(178,18,6),(16562,30,1),(16434,33,7)]),(17734,[(306,1,5),(50,6,2),(16562,30,1),(178,67,7),(16434,72,4)]),(18434,(aV.triples 15 7 3 10 0x3c68615e34292d081854840a4a310514d807024901891300e29970e14cb8392)),(18435,(aV.triples 12 7 3 11 0x34aa82f18a4b4230a4e8e0b362828d9c0924312464e481970a05ce2b0c28a)),(18438,(aV.triples 15 7 3 22 0xc7861463839231c18518f0a48c7071463829211009577704ab9d026409818a04c085624064890011586028a81c18900f02c80701654300aa01a08500d0248060125420112)),(18498,(aV.triples 15 6 3 6 0x1e40b21e00b2fdc12afd812aee8132a300aa)),(18499,(aV.triples 9 7 3 6 0x43152732a0d5458eaca9d5503b32)),(18502,[(306,4,5),(170,5,5),(178,6,0),(298,59,3),(16682,59,3),(16562,59,4)]),(18506,[(162,6,5),(16546,6,7),(178,29,6),(170,30,0),(16562,48,2)]),(18514,[(306,2,7),(298,6,0),(16682,30,1),(16674,82,7)]),(18566,(aV.triples 15 7 3 10 0x1c880544f412ac740c502604a81302154280aaa1404550a00a882821440400a)),(18626,[(170,1,2),(42,5,5),(298,19,0),(16682,30,1),(16426,34,0)]),(18630,[(170,1,6),(42,6,5),(16682,30,1),(298,67,7),(16426,72,5)]),(19458,(aV.triples 15 7 3 16 0x9445413a21c0b420614e10292aea1815750a0a310514988312c601c11300e48180714cbc30a45e1493220a09110605c5c222)),(19522,(aV.triples 15 6 3 16 0x1e40b21e00b2fdc12afd812a5d802a3d803278c222a300aa430132e2c02aa280a282c0a242c032a20122824122424022))
]
def cZB (u: Nat): List (Nat × Nat × Nat) :=
  ((eAf.find? (fun k=> k.1 == u)).map Prod.snd).getD []
def a8m (p: Nat × Nat) (t: Nat × Nat × Nat): Bool :=
  match aAt[t.2.1]? with
  | none=> false
  | some rows =>
    match (rows ())[t.2.2]? with
    | none=> false
    | some r=> r.coeff.pairs.contains p
lemma bwE {p: Nat × Nat} {t: Nat × Nat × Nat}
    (h: a8m p t=true): p ∈ ai0.flatMap (fun r=> r.coeff.pairs):= by
  unfold a8m at h
  cases a: aAt[t.2.1]? with
  | none=> simp [a] at h
  | some rows =>
    cases b: (rows ())[t.2.2]? with
    | none=> simp [a,b] at h
    | some r =>
      have hr: r ∈ (aAt.map (fun p=> p ())).flatten :=
        List.mem_flatten_of_mem (List.mem_map.mpr ⟨rows,List.mem_of_getElem? a,rfl⟩) (List.mem_of_getElem? b)
      rw [dPr] at hr
      exact List.mem_flatMap.mpr ⟨r,hr,List.contains_iff_mem.mp (by simpa [a,b] using h)⟩
def e92 (u v: Nat): Bool :=
  axw.contains (u,v) ||
    (cZB u).any (fun t=> (t.1 == v) && a8m (u,v) t)
lemma dWl {u v: Nat} (h: e92 u v=true) :
    (u,v) ∈ cXy:= by
  have eq: Bool.or (axw.contains (u,v))
      ((cZB u).any (fun t=> (t.1 == v) && a8m (u,v) t))=true:= h
  rw [Bool.or_eq_true] at eq
  apply List.mem_append.mpr
  rcases eq with a | a
  · exact Or.inr (List.contains_iff_mem.mp a)
  · obtain ⟨tag,_,good⟩ := List.any_eq_true.mp a
    exact Or.inl (bwE (Bool.and_eq_true_iff.mp good).2)
def aNc: List Nat:= aV.unpack 15 609 0x7102e105c10b8016443c885901b201e402c5078a0b1056203c405860b0a16102c185829b0516086c107820b0356062c095810f021602ac04d808b0056006c007800ac21d842b00d600ec015303a605484a901d202a305450a8935122a20d440e88150c2a10541ca8315052a087410a8195026a045404a8035003a005310a60148c69185221a441c88290a5212a42348439085204a40548069007200a2a345428a0d140e28144528895111a221c4428825102a203440388050d2a1a1430a86070c0a16942c285250a0e141426284a5092a12342438485089a111c2228425082a103c2068407080a0e141828295051a0a1412a824d048a08541068207040a06940c6818502ca05340a28125021a041c08280e501aa033406380c5016a029404a808f011a021c042806500aa013c0268047008a00d40128015001e00340038004e20dc41380a7006e009a81b5026824d00da0131826284c4a9891310a6206c40986130b26144c249841b0826084c0c981530226024c029801b0025504a80946528c25124a22944328835104a129421a8425024a0294032803500496192c125064a06940926924c2494492492452486490692092292443488490a9211a4224824902d2052406480690091c5238246148c0d181229245148a19141a282442488291032203440487090c521864304850909521264244842908321034204834906520c2416482a905320a341448259049208b41148219041a08240e481a903120524094810d0212032405680a9013202340448059009200b40148019001a002330c6608ca5194232446448c85190632066408c43188331046128c2198423064608cc11181330246028c03180330045c08b0115522a845448a8515062a065408a29144328845048a051406280650089c9138226244c28983130326044a489419282242448289031203240447088c91186230445488a51142226444a889311232244444c889110e221444188819102218442c885310a221244218841908220e441a883110522094410c8211033206440a881310232044404c809100e20144018801900218a431286210c12181430085490a86150428485030a02131426184c1094a128c2508491091212142418481890211942318461089611242228443088311042168429084a108c210c42108321046208840d08161026204840508061006200838507060e04182830306020b2416182c105520a8c1508289050e0a141418281850209a4131826104a209241228243048309041168229044a088c110c221042a0846108820d0412081c102c2050406080610081c9038a07040d481a5034206240c38185030606060c0816902ca05840a58149028a050c0a0c141026204a409281230243048408981118222042c0848107020a040e08181018202038406480c50186030405480a50146028404c80950126024604880898112021c042808301030204034806500c6018402c805500a60146028804b0092011602280430083010401c8035006600c6018802d00520094011c0230043008400cc019002b0054009c01300230044006800b001300240038005800a000e00180018002
def DM (u: Nat): Bool :=
  (abO aNc 920 0 2 u).all (fun v=> e92 u v)
lemma d8a :
    ((z7 ++ z8 ++ z9 ++ zj).map Bucket.u).filter
      (fun u=> kN.testBit u && u.testBit 1)= aNc:= XJ
lemma bKA {u: Nat} (hc: n8.testBit u=true)
    (ht: kN.testBit u=true) (hu: u.testBit 1=true): u ∈ aNc:= by
  rw [← d8a]
  exact List.mem_filter.mpr ⟨a5D hc,by simp [ht,hu]⟩
end aY
end
section
open dD dM dM.Num
namespace dL

end dL
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abh
private lemma complete: Complete plan.grid:= by
  unfold Complete
  decide
private lemma QY: plan.lK ⟨0,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JQ: nP 0 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):= by decide
private lemma QZ: plan.lK ⟨1,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma JR: nP 0 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):= by decide
private lemma ayE: plan.lK ⟨2,by decide⟩ := by
  unfold jP.lK nW
  decide
private lemma adS: nP 0 (plan.head ⟨2,by decide⟩) =
    some ((plan.options ⟨2,by decide⟩).map Choice.cap):= by decide
private lemma xG : ∀ i: Fin plan.groups.length,plan.lK i:= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩) i
  rcases h with rfl | rfl | rfl
  · exact QY
  · exact QZ
  · exact ayE
private lemma vk : ∀ i: Fin plan.groups.length,nP 0 (plan.head i)= some ((plan.options i).map Choice.cap):= by
  intro i
  have h: i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩ := (by decide : ∀ i: Fin plan.groups.length,i= ⟨0,by decide⟩ ∨ i= ⟨1,by decide⟩ ∨ i= ⟨2,by decide⟩) i
  rcases h with rfl | rfl | rfl
  · exact JQ
  · exact JR
  · exact adS
private def required: Gh:= ko []
private def kL: List QW:= [vF.loss]
private lemma outer: kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:= by
  decide +kernel
lemma excludes {ε: ℝ} {μ: Dist} {s: Finset (Words 2)} {p: Profile 3}
    (laws: Laws ε μ) (valid: Valid μ keyOf (tracked jg (nP 0)))
    (entry: gT (c7 μ 3) s {0,1,2} false p)
    (hm: b9 s 0 1= 920) (hu: b9 (support p) 0 2= 1093)
    (hv: b9 (support p) 1 2= 4402): False:= by
  have inputs:= Bj (plan:= plan) (L:= nP 0) entry complete hm hu hv xG vk
  have hRequired: Sat (mJ plan.grid (support p)) required:= by simp [required,Sat,ko]
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ := List.mem_map.mp learned
    simp only [kL,List.mem_cons,List.not_mem_nil,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 xW
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abh
end
end
end
end
