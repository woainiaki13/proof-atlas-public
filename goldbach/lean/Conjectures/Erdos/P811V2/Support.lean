import Conjectures.Erdos.P811V2.Limit
import Conjectures.Erdos.P811V2.M61
import Conjectures.Erdos.P811V2.M32
import Conjectures.Erdos.P811V2.LP01
import Conjectures.Erdos.P811V2.LP02
import Conjectures.Erdos.P811V2.LP03
import Conjectures.Erdos.P811V2.LP04
import Conjectures.Erdos.P811V2.LP05
import Conjectures.Erdos.P811V2.LP06
import Conjectures.Erdos.P811V2.LP07
import Conjectures.Erdos.P811V2.LP08
import Conjectures.Erdos.P811V2.LP09
import Conjectures.Erdos.P811V2.LP10
import Conjectures.Erdos.P811V2.LP11
import Conjectures.Erdos.P811V2.LP12
import Conjectures.Erdos.P811V2.LP13
import Conjectures.Erdos.P811V2.LP14
import Conjectures.Erdos.P811V2.LP15
import Conjectures.Erdos.P811V2.LP16
import Conjectures.Erdos.P811V2.LP17
import Conjectures.Erdos.P811V2.LP18
import Conjectures.Erdos.P811V2.LP19
import Conjectures.Erdos.P811V2.LP20
import Conjectures.Erdos.P811V2.LP21
import Conjectures.Erdos.P811V2.LP22
import Conjectures.Erdos.P811V2.LP23
import Conjectures.Erdos.P811V2.LP24
import Conjectures.Erdos.P811V2.LP25
import Conjectures.Erdos.P811V2.LP26
import Conjectures.Erdos.P811V2.LP27
import Conjectures.Erdos.P811V2.LP28
import Conjectures.Erdos.P811V2.LP29
import Conjectures.Erdos.P811V2.LP30
import Conjectures.Erdos.P811V2.LP31
import Conjectures.Erdos.P811V2.LP32
import Conjectures.Erdos.P811V2.LP33
import Conjectures.Erdos.P811V2.LP34
import Conjectures.Erdos.P811V2.LP35

set_option maxHeartbeats 25000000 in
section
set_option maxRecDepth 30000 in
section
namespace P811
open Finset MeasureTheory bY dD eD eW d5 jG m9 mD f9
open eD renaming c7 → lawsMeasure
open dD renaming e4 → pairMask
open d5 renaming iE → PairValid, jg → lastCaps, kC → middleCaps, m8 → orbitClosure
open eW renaming oR → pairTrace, b9 → orderedMask

/- For every listed certificate the second component proves its validity.
   The coverage check depends only on the root indices. -/
private def checkedPackets : List { c : bT.Packet // bT.valid c = true } := [
  ⟨bT.dRC.cert, bT.dRC.verified⟩,
  ⟨bT.e7j.cert, bT.e7j.verified⟩,
  ⟨bT.e7l.cert, bT.e7l.verified⟩,
  ⟨bT.G8.cert, bT.G8.verified⟩,
  ⟨bT.e6R.cert, bT.e6R.verified⟩,
  ⟨bT.e6T.cert, bT.e6T.verified⟩,
  ⟨bT.e7a.cert, bT.e7a.verified⟩,
  ⟨bT.e7b.cert, bT.e7b.verified⟩,
  ⟨bT.e7d.cert, bT.e7d.verified⟩,
  ⟨bT.e7h.cert, bT.e7h.verified⟩,
  ⟨bT.e7i.cert, bT.e7i.verified⟩,
  ⟨bT.e7k.cert, bT.e7k.verified⟩,
  ⟨bT.e6t.cert, bT.e6t.verified⟩,
  ⟨bT.e6E.cert, bT.e6E.verified⟩,
  ⟨bT.e6M.cert, bT.e6M.verified⟩,
  ⟨bT.e6P.cert, bT.e6P.verified⟩,
  ⟨bT.e6Q.cert, bT.e6Q.verified⟩,
  ⟨bT.e6S.cert, bT.e6S.verified⟩,
  ⟨bT.e6X.cert, bT.e6X.verified⟩,
  ⟨bT.e75.cert, bT.e75.verified⟩,
  ⟨bT.e76.cert, bT.e76.verified⟩,
  ⟨bT.e78.cert, bT.e78.verified⟩,
  ⟨bT.e79.cert, bT.e79.verified⟩,
  ⟨bT.e7c.cert, bT.e7c.verified⟩,
  ⟨bT.e7e.cert, bT.e7e.verified⟩,
  ⟨bT.e7g.cert, bT.e7g.verified⟩,
  ⟨bT.et4.cert, bT.et4.verified⟩,
  ⟨bT.etx.cert, bT.etx.verified⟩,
  ⟨bT.etH.cert, bT.etH.verified⟩,
  ⟨bT.e6s.cert, bT.e6s.verified⟩,
  ⟨bT.e6x.cert, bT.e6x.verified⟩,
  ⟨bT.e6y.cert, bT.e6y.verified⟩,
  ⟨bT.e6B.cert, bT.e6B.verified⟩,
  ⟨bT.e6D.cert, bT.e6D.verified⟩,
  ⟨bT.e6I.cert, bT.e6I.verified⟩,
  ⟨bT.e6J.cert, bT.e6J.verified⟩,
  ⟨bT.e6L.cert, bT.e6L.verified⟩,
  ⟨bT.e6N.cert, bT.e6N.verified⟩,
  ⟨bT.e6O.cert, bT.e6O.verified⟩,
  ⟨bT.e6W.cert, bT.e6W.verified⟩,
  ⟨bT.e6Z.cert, bT.e6Z.verified⟩,
  ⟨bT.e71.cert, bT.e71.verified⟩,
  ⟨bT.e73.cert, bT.e73.verified⟩,
  ⟨bT.e74.cert, bT.e74.verified⟩,
  ⟨bT.e77.cert, bT.e77.verified⟩,
  ⟨bT.e7f.cert, bT.e7f.verified⟩,
  ⟨bT.et2.cert, bT.et2.verified⟩,
  ⟨bT.et3.cert, bT.et3.verified⟩,
  ⟨bT.et9.cert, bT.et9.verified⟩,
  ⟨bT.eto.cert, bT.eto.verified⟩,
  ⟨bT.etq.cert, bT.etq.verified⟩,
  ⟨bT.ets.cert, bT.ets.verified⟩,
  ⟨bT.etv.cert, bT.etv.verified⟩,
  ⟨bT.etw.cert, bT.etw.verified⟩,
  ⟨bT.etC.cert, bT.etC.verified⟩,
  ⟨bT.etD.cert, bT.etD.verified⟩,
  ⟨bT.etF.cert, bT.etF.verified⟩,
  ⟨bT.etG.cert, bT.etG.verified⟩,
  ⟨bT.e6u.cert, bT.e6u.verified⟩,
  ⟨bT.e6w.cert, bT.e6w.verified⟩,
  ⟨bT.e6A.cert, bT.e6A.verified⟩,
  ⟨bT.e6C.cert, bT.e6C.verified⟩,
  ⟨bT.e6G.cert, bT.e6G.verified⟩,
  ⟨bT.e6H.cert, bT.e6H.verified⟩,
  ⟨bT.e6V.cert, bT.e6V.verified⟩,
  ⟨bT.e6Y.cert, bT.e6Y.verified⟩,
  ⟨bT.e70.cert, bT.e70.verified⟩,
  ⟨bT.e72.cert, bT.e72.verified⟩,
  ⟨bT.esX.cert, bT.esX.verified⟩,
  ⟨bT.esY.cert, bT.esY.verified⟩,
  ⟨bT.et0.cert, bT.et0.verified⟩,
  ⟨bT.et1.cert, bT.et1.verified⟩,
  ⟨bT.et7.cert, bT.et7.verified⟩,
  ⟨bT.et8.cert, bT.et8.verified⟩,
  ⟨bT.ete.cert, bT.ete.verified⟩,
  ⟨bT.etg.cert, bT.etg.verified⟩,
  ⟨bT.etl.cert, bT.etl.verified⟩,
  ⟨bT.etn.cert, bT.etn.verified⟩,
  ⟨bT.etp.cert, bT.etp.verified⟩,
  ⟨bT.etr.cert, bT.etr.verified⟩,
  ⟨bT.ett.cert, bT.ett.verified⟩,
  ⟨bT.etu.cert, bT.etu.verified⟩,
  ⟨bT.etA.cert, bT.etA.verified⟩,
  ⟨bT.etB.cert, bT.etB.verified⟩,
  ⟨bT.e6z.cert, bT.e6z.verified⟩,
  ⟨bT.e6F.cert, bT.e6F.verified⟩,
  ⟨bT.e6U.cert, bT.e6U.verified⟩,
  ⟨bT.eAw.cert, bT.eAw.verified⟩,
  ⟨bT.esU.cert, bT.esU.verified⟩,
  ⟨bT.esV.cert, bT.esV.verified⟩,
  ⟨bT.esW.cert, bT.esW.verified⟩,
  ⟨bT.esZ.cert, bT.esZ.verified⟩,
  ⟨bT.et5.cert, bT.et5.verified⟩,
  ⟨bT.et6.cert, bT.et6.verified⟩,
  ⟨bT.etb.cert, bT.etb.verified⟩,
  ⟨bT.etd.cert, bT.etd.verified⟩,
  ⟨bT.etf.cert, bT.etf.verified⟩,
  ⟨bT.eti.cert, bT.eti.verified⟩,
  ⟨bT.etj.cert, bT.etj.verified⟩,
  ⟨bT.etz.cert, bT.etz.verified⟩,
  ⟨bT.eAt.cert, bT.eAt.verified⟩,
  ⟨bT.eAu.cert, bT.eAu.verified⟩,
  ⟨bT.eAv.cert, bT.eAv.verified⟩,
  ⟨bT.esT.cert, bT.esT.verified⟩,
  ⟨bT.eAs.cert, bT.eAs.verified⟩,
  ⟨bT.e6K.cert, bT.e6K.verified⟩,
  ⟨bT.etE.cert, bT.etE.verified⟩,
  ⟨bT.e6v.cert, bT.e6v.verified⟩,
  ⟨bT.etm.cert, bT.etm.verified⟩]

private def roots : List Nat := checkedPackets.map fun c => c.val.root

private theorem covers_initial :
    D5.failures.all (fun m => m == 103 || roots.contains m) = true := by
  decide +kernel

private theorem initial_exclusions {ε : ℝ} {μ : Dist} (laws : Laws ε μ)
    (m : Nat) (hm : m ∈ D5.failures) :
    lawsMeasure μ 2 {p | ∃ f, Renames (pairMask p) m f} = 0 := by
  have h := List.all_eq_true.mp covers_initial m hm
  rcases Bool.or_eq_true_iff.mp h with special | member
  · have eq : m = 103 := beq_iff_eq.mp special
    subst m
    exact bT.aj5.excludes laws
  · have mem : m ∈ roots := List.contains_iff_mem.mp member
    unfold roots at mem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    exact bT.packetExcludes c.val c.property laws

private theorem early_exclusions :
    ∀ ε, ∀ m ∈ C7.Nd, ∀ μ : Dist, Laws ε μ →
      PairValid μ (orbitClosure [2012,5905,760,684]) →
      lawsMeasure μ 2 {p | pairMask p = m} = 0 := by
  intro _ m hm _ laws valid
  simp only [C7.Nd,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dL.coA laws
  · exact vO.coB laws
  · exact dL.coC laws
  · exact dL.coD laws
  · exact vO.coE laws valid
  · exact vO.bKw laws valid

private theorem middle_exclusions :
    ∀ ε, ∀ m ∈ tP.dropped, ∀ μ : Dist, Laws ε μ →
      PairValid μ middleCaps → lawsMeasure μ 2 {p | pairMask p = m} = 0 := by
  intro ε m hm μ laws valid
  simp only [tP.dropped,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dL.e9m laws
  · exact dL.dX8 laws
  · exact dL.dX9 laws
  · exact Ej.aTP laws
  · exact Ej.aTQ laws
  · exact Ej.aTR laws
  · exact xg.dKU laws valid
  · exact f7.dKW laws valid

theorem final_caps {ε : ℝ} {μ : Dist} (laws : Laws ε μ) : PairValid μ lastCaps := by
  have initial := D5.d6W laws (initial_exclusions laws)
  have intermediate := dM.aKT laws initial
  have middle := vO.Gb laws intermediate (early_exclusions ε)
  have late := tP.aMQ laws middle middle_exclusions
  exact abX.aUb laws late

end P811

/- The seven terminal anchor cases -/

section
namespace aY
open Finset MeasureTheory bY eW dD d5 eD
open f9
private lemma cxG: gN N5.grid:= p8ok
private lemma cxH: gN Kz.grid:= p8ok
private lemma cxI: gN N6.grid:= p8ok
private lemma cxJ: gN EW.grid:= p8ok
private lemma cxK: gN N7.grid:= p8ok
private lemma cxL: gN DG.grid:= p8ok
private lemma cxM: gN Jy.grid:= p8ok
private lemma cxN: gN a3e.grid:= p8ok
private lemma cxO: gN Yk.grid:= p8ok
private lemma cxP: gN NY.grid:= p8ok
private lemma cff: gN R7.grid:= p8ok
private lemma cfh: gN Nv.grid:= p8ok
lemma denyAnchor1880D0 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 0 4 (· ∈ jg) p) (hm: b9 s 0 1= 1880): False:= by
  have hu:= zU h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := dX5 hu hb (bGS (hm ▸ Ni h (by decide) (fun _ hn=> zU hn)))
  rcases hc' with duals | pins
  · obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp duals
    have he:= List.all_eq_true.mp d1W r hr
    exact a5N h (hm.symm ▸ he) hp
  · simp only [cfa,List.mem_cons,List.not_mem_nil,or_false] at pins
    rcases pins with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · exact z6 laws hc h cxw cxG hm
        (congrArg Prod.fst h0) (congrArg Prod.snd h0) ⟨1,by decide⟩ 2 rfl rfl
        (by decide) a0L c3f
    · exact z6 laws hc h cxx cxH hm
        (congrArg Prod.fst h1) (congrArg Prod.snd h1) ⟨2,by decide⟩ 2 rfl rfl
        (by decide) R6 c3g
    · exact z6 laws hc h cxy cxI hm
        (congrArg Prod.fst h2) (congrArg Prod.snd h2) ⟨1,by decide⟩ 2 rfl rfl
        (by decide) a0M c3h
    · exact z6 laws hc h cxz cxJ hm
        (congrArg Prod.fst h3) (congrArg Prod.snd h3) ⟨1,by decide⟩ 2 rfl rfl
        (by decide) Jq c3i
    · exact z6 laws hc h cxA cxK hm
        (congrArg Prod.fst h4) (congrArg Prod.snd h4) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) a0N c3j
    · exact z6 laws hc h cxB cxL hm
        (congrArg Prod.fst h5) (congrArg Prod.snd h5) ⟨2,by decide⟩ 2 rfl rfl
        (by decide) Fo c3k
    · exact z6 laws hc h cxC cxM hm
        (congrArg Prod.fst h6) (congrArg Prod.snd h6) ⟨1,by decide⟩ 2 rfl rfl
        (by decide) Nl c3l
    · exact z6 laws hc h cxD cxN hm
        (congrArg Prod.fst h7) (congrArg Prod.snd h7) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) ai8 c3m
    · exact z6 laws hc h cxE cxO hm
        (congrArg Prod.fst h8) (congrArg Prod.snd h8) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) aaW c3n
    · exact z6 laws hc h cxF cxP hm
        (congrArg Prod.fst h9) (congrArg Prod.snd h9) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) a5S c3o
    · exact z6 laws hc h cfd cff hm
        (congrArg Prod.fst h10) (congrArg Prod.snd h10) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) abL bzP
    · exact z6 laws hc h cfe cfh hm
        (congrArg Prod.fst h11) (congrArg Prod.snd h11) ⟨1,by decide⟩ 1 rfl rfl
        (by decide) a5R bzQ
end aY
end

section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4
open mD m9 nD
lemma dG9 {g: Data} (h: g ∈ wD): Nonempty (jv g 0 2):= by
  simp only [wD,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨aW1⟩
  · exact ⟨aW2⟩
  · exact ⟨aW3⟩
  · exact ⟨aW4⟩
  · exact ⟨aW5⟩
  · exact ⟨aW6⟩
  · exact ⟨aW7⟩
  · exact ⟨aW8⟩
  · exact ⟨aW9⟩
  · exact ⟨aWa⟩
  · exact ⟨aH7⟩
  · exact ⟨aH8⟩
  · exact ⟨aH9⟩
  · exact ⟨aHa⟩
  · exact ⟨aHb⟩
  · exact ⟨aHc⟩
  · exact ⟨aHd⟩
  · exact ⟨aHe⟩
  · exact ⟨aHf⟩
  · exact ⟨aHg⟩
  · exact ⟨aHh⟩
  · exact ⟨aHi⟩
  · exact ⟨aHj⟩
  · exact ⟨aHk⟩
  · exact ⟨aHl⟩
  · exact ⟨aHm⟩
  · exact ⟨aHn⟩
  · exact ⟨aHo⟩
  · exact ⟨aHp⟩
private lemma cgE {m: Nat} (h: m ∈ jg) :
    kN.testBit m= true:= by
  obtain ⟨g,sub,n,hn,f,hf⟩ := h
  exact Cu sub (by simpa [jg,Cz] using hn) hf
lemma denyAnchor920D0 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 0 2 (· ∈ jg) p)
    (hm: b9 s 0 1= 920): False:= by
  have hu:= zU h.cap02
  have ht:= cgE h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := e9g hu ht hb
    (a5O (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
      (cgE h.cap12))
  rcases hc' with duals | pending
  · obtain ⟨t,hr,hp⟩ := List.mem_flatMap.mp duals
    exact a5N h (hm.symm ▸ (List.all_eq_true.mp dpm t hr)) hp
  · obtain ⟨r,hpair,ok⟩ := bvi pending
    obtain ⟨i,_,_,hmb,hub,hvb,hzero,htwo,hM,hU,hV⟩ := ok
    let g:= wD[i]
    obtain ⟨closed⟩ := dG9 (g:=g) (List.getElem_mem i.isLt)
    let e:= qK hM
    have hm' : Renames (b9 s 0 1) g.m e:= hm.symm ▸ hM
    have hu' : Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u e:= by
      change Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hU
    have hv' : Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v e:= by
      change Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hV
    exact closed.ae1 laws hc h e r.flip hzero htwo
      hm' hu' hv' ⟨hmb,hub,hvb⟩
end aY
end

section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4
open mD m9 nD
lemma cZU {g: Data} (h: g ∈ tO): Nonempty (jv g 0 5):= by
  simp only [tO,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨aVx⟩
  · exact ⟨aVy⟩
  · exact ⟨aVz⟩
  · exact ⟨aVA⟩
  · exact ⟨aVB⟩
  · exact ⟨aVC⟩
  · exact ⟨aVD⟩
  · exact ⟨aVE⟩
  · exact ⟨aVF⟩
  · exact ⟨aVG⟩
  · exact ⟨aH0⟩
  · exact ⟨aH1⟩
  · exact ⟨aH2⟩
  · exact ⟨aH3⟩
private lemma ba0 {m: Nat} (h: m ∈ jg) :
    kN.testBit m= true:= by
  obtain ⟨g,sub,n,hn,f,hf⟩ := h
  exact Cu sub (by simpa [jg,Cz] using hn) hf
lemma denyAnchor656D0 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 0 5 (· ∈ jg) p)
    (hm: b9 s 0 1= 656): False:= by
  have hu:= zU h.cap02
  have ht:= ba0 h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := e9c hu ht hb
    (a5O (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
      (ba0 h.cap12))
  rcases hc' with duals | pending
  · obtain ⟨t,hr,hp⟩ := List.mem_flatMap.mp duals
    exact a5N h (hm.symm ▸ (List.all_eq_true.mp dpi t hr)) hp
  · obtain ⟨r,hpair,ok⟩ := bvf pending
    obtain ⟨i,_,_,hmb,hub,hvb,hzero,htwo,hM,hU,hV⟩ := ok
    let g:= tO[i]
    obtain ⟨closed⟩ := cZU (g:=g) (List.getElem_mem i.isLt)
    let e:= qK hM
    have hm' : Renames (b9 s 0 1) g.m e:= hm.symm ▸ hM
    have hu' : Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u e:= by
      change Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hU
    have hv' : Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v e:= by
      change Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hV
    exact closed.ae1 laws hc h e r.flip hzero htwo
      hm' hu' hv' ⟨hmb,hub,hvb⟩
end aY
end

section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4
open mD m9 nD
lemma cZW {g: Data} (h: g ∈ LG): Nonempty (jv g 5 1):= by
  simp only [LG,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨aVR⟩
  · exact ⟨aVS⟩
  · exact ⟨aVT⟩
  · exact ⟨aVU⟩
  · exact ⟨aVV⟩
  · exact ⟨aVW⟩
  · exact ⟨aVX⟩
  · exact ⟨aVY⟩
  · exact ⟨aVZ⟩
  · exact ⟨aW0⟩
  · exact ⟨aH4⟩
  · exact ⟨aH5⟩
  · exact ⟨aH6⟩
private lemma ba2 {m: Nat} (h: m ∈ jg) :
    kN.testBit m= true:= by
  obtain ⟨g,sub,n,hn,f,hf⟩ := h
  exact Cu sub (by simpa [jg,Cz] using hn) hf
lemma denyAnchor662D5 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 5 1 (· ∈ jg) p)
    (hm: b9 s 0 1= 662): False:= by
  have hu:= zU h.cap02
  have ht:= ba2 h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := e9e hu ht hb
    (a5O (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
      (ba2 h.cap12))
  rcases hc' with duals | pending
  · obtain ⟨t,hr,hp⟩ := List.mem_flatMap.mp duals
    exact a5N h (hm.symm ▸ (List.all_eq_true.mp dpk t hr)) hp
  · obtain ⟨r,hpair,ok⟩ := bvh pending
    obtain ⟨i,_,_,hmb,hub,hvb,hzero,htwo,hM,hU,hV⟩ := ok
    let g:= LG[i]
    obtain ⟨closed⟩ := cZW (g:=g) (List.getElem_mem i.isLt)
    let e:= qK hM
    have hm' : Renames (b9 s 0 1) g.m e:= hm.symm ▸ hM
    have hu' : Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u e:= by
      change Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hU
    have hv' : Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v e:= by
      change Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hV
    exact closed.ae1 laws hc h e r.flip hzero htwo
      hm' hu' hv' ⟨hmb,hub,hvb⟩
end aY
end

section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4
open mD m9 nD
lemma cZV {g: Data} (h: g ∈ Nk): Nonempty (jv g 4 5):= by
  simp only [Nk,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨aVH⟩
  · exact ⟨aVI⟩
  · exact ⟨aVJ⟩
  · exact ⟨aVK⟩
  · exact ⟨aVL⟩
  · exact ⟨aVM⟩
  · exact ⟨aVN⟩
  · exact ⟨aVO⟩
  · exact ⟨aVP⟩
  · exact ⟨aVQ⟩
private lemma ba1 {m: Nat} (h: m ∈ jg) :
    kN.testBit m= true:= by
  obtain ⟨g,sub,n,hn,f,hf⟩ := h
  exact Cu sub (by simpa [jg,Cz] using hn) hf
lemma denyAnchor657D4 {ε: ℝ} {μ: Dist} (laws: Laws ε μ) (hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 4 5 (· ∈ jg) p)
    (hm: b9 s 0 1= 657): False:= by
  have hu:= zU h.cap02
  have ht:= ba1 h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := e9d hu ht hb
    (a5O (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
      (ba1 h.cap12))
  rcases hc' with duals | pending
  · obtain ⟨t,hr,hp⟩ := List.mem_flatMap.mp duals
    exact a5N h (hm.symm ▸ (List.all_eq_true.mp dpj t hr)) hp
  · obtain ⟨r,hpair,ok⟩ := bvg pending
    obtain ⟨i,_,_,hmb,hub,hvb,hzero,htwo,hM,hU,hV⟩ := ok
    let g:= Nk[i]
    obtain ⟨closed⟩ := cZV (g:=g) (List.getElem_mem i.isLt)
    let e:= qK hM
    have hm' : Renames (b9 s 0 1) g.m e:= hm.symm ▸ hM
    have hu' : Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u e:= by
      change Renames
        (b9 (support p) (kZ r.flip 0) (kZ r.flip 2)) g.u r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hU
    have hv' : Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v e:= by
      change Renames
        (b9 (support p) (kZ r.flip 1) (kZ r.flip 2)) g.v r.color
      cases hf: r.flip <;>
        simpa [g,kZ,hf,hpair,Equiv.swap_apply_def] using hV
    exact closed.ae1 laws hc h e r.flip hzero htwo
      hm' hu' hv' ⟨hmb,hub,hvb⟩
end aY
end

section
namespace aY
open Finset MeasureTheory bY eW dD d5 eD
open f9 nD
private lemma aBY {m: Nat} (h: m ∈ jg) :
    kN.testBit m= true:= by
  obtain ⟨g,sub,n,hn,f,hf⟩ := h
  exact Cu sub (by simpa [jg,Cz] using hn) hf
lemma denyAnchor692D4 {ε: ℝ} {μ: Dist} (_laws: Laws ε μ) (_hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 4 1 (· ∈ jg) p) (hm: b9 s 0 1= 692): False:= by
  have hu:= zU h.cap02
  have ht:= aBY h.cap02
  have hb:= (Ep h (by decide)).1
  have lookup:= e9f hu ht hb
    (a5O (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
      (aBY h.cap12))
  rcases lookup with duals | pins
  · obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp duals
    exact a5N h (hm.symm ▸ (List.all_eq_true.mp dpl r hr)) hp
  · simp only [cOn,List.not_mem_nil] at pins
end aY
end

section
namespace aY
open Finset MeasureTheory bY eW dD d5 eD
open f9
lemma denyAnchor920D2 {ε: ℝ} {μ: Dist} (_laws: Laws ε μ) (_hc: iE μ jg)
    {s: Finset (Words 2)} {p: Profile 3}
    (h: Entry (c7 μ 3) s 2 3 (· ∈ jg) p) (hm: b9 s 0 1= 920): False:= by
  have hu:= zU h.cap02
  have hb:= (Ep h (by decide)).1
  have hc' := e9h hu hb (hm ▸ Ni h (by decide) (fun _ hn=> zU hn))
  rcases hc' with duals | pins
  · obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp duals
    have he:= List.all_eq_true.mp dpn r hr
    exact a5N h (hm.symm ▸ he) hp
  · simp only [cOo,List.not_mem_nil] at pins
end aY
end

namespace P811
open Finset MeasureTheory bY dD eD eW d5 jG m9 mD f9 aY
open eD renaming c7 → lawsMeasure
open dD renaming e4 → pairMask
open d5 renaming iE → PairValid, jg → lastCaps
open eW renaming oR → pairTrace, b9 → orderedMask

private theorem positive_anchors : Bq.ND := by
  intro a ha
  simp only [Bq.Nw, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact denyAnchor656D0
  · exact denyAnchor657D4
  · exact denyAnchor662D5
  · exact denyAnchor692D4
  · exact denyAnchor920D0
  · exact denyAnchor920D2
  · exact denyAnchor1880D0

/- Split the support according to whether it contains a diagonal word -/

private lemma no_diagonal {ε: ℝ} {μ: Dist} (laws: Laws ε μ)
    (valid: PairValid μ lastCaps) {s: Finset (Words 2)}
    (live: lawsMeasure μ 2 {p | support p= s} ≠ 0)
    (hn : ∀ q ∈ s,q 0 ≠ q 1): False:= by
  obtain ⟨p,hp,hnormal⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae live
    (ae_restrict_of_ae (Dx.b9I laws valid))
  change support p= s at hp
  have hpd: F7 p:= by simpa only [F7,hp] using hn
  obtain ⟨m,hm,f,hf⟩ := hnormal hpd
  have half0: nW m ({0,1,2}: Finset Col) false:= by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  let e:= qK hf
  have hinv: Renames m (pairMask p) e.symm :=
    Gp.ebO (show Renames (pairMask p) m e from hf)
  let J: Finset Col:= ({0,1,2}: Finset Col).map e.symm.toEmbedding
  have hhalf: nW (orderedMask s 0 1) J false:= by
    rw [← hp,gC]
    exact Dx.enO e.symm hinv half0
  obtain ⟨z,hz⟩ := QV live hhalf (Or.inr hn) laws.eps
    (laws.mixing 2 0 J hhalf.1) (laws.uniform 3) laws.triangle
  have nd : ¬ Diagonal (support z) 0 1:= by
    rintro ⟨w,hw,hwe⟩
    let q:= Fin.init w
    have eq: Fin.snoc q (w (Fin.last 2))= w:= Fin.snoc_init_self w
    have hq: q ∈ s:= (hz.extendsPair q).2 ⟨w (Fin.last 2),eq.symm ▸ hw⟩
    exact hn q hq hwe
  let key: Key:= ⟨⟨orderedMask (support z) 0 1,J,false⟩,
    orderedMask (support z) 0 2,orderedMask (support z) 1 2⟩
  have hhalf' : nW (orderedMask (support z) 0 1) J false:= hz.pairMask01 ▸ hhalf
  have hkey: keyOf (support z) key :=
    ⟨rfl,rfl,rfl,hhalf',nd,hz.agree,hz.disagree⟩
  obtain ⟨z',he,hbad⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz.live
    (ae_restrict_of_ae (Gp.cNm laws valid))
  change support z' = support z at he
  have hz' : keyOf (support z') key:= he.symm ▸ hkey
  exact hbad key hz'

theorem trace_bound : TraceBound := by
  intro ε μ laws
  classical
  by_contra hlow
  obtain ⟨s,live⟩ := af8
    (show lawsMeasure μ 2 {p | pairTrace p< 1/6} ≠ 0 from hlow)
  have valid:= final_caps laws
  by_cases hd : ∃ d: Col, ![d,d] ∈ s
  · obtain ⟨d,hd⟩ := hd
    obtain ⟨p,hp,hu,hcap⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae live
      (ae_restrict_of_ae ((laws.uniform 2).and valid))
    change support p= s∧ pairTrace p< 1/6 at hp
    obtain ⟨m,hm,f,hf⟩ := Rd.cB1 p hcap hu hp.2
    let e:= qK hf
    let t:= s.map (l5 e 2).toEmbedding
    have reLive: lawsMeasure (l6 e μ) 2
        {q | support q= t∧ pairTrace q< 1/6} ≠ 0:= by
      change ((lawsMeasure μ 2).map (j7 e 2)) _ ≠ 0
      apply oT e 2 (lawsMeasure μ 2) live
      intro q hq
      have eq: pairTrace (j7 e 2 q)= pairTrace q:= by
        simpa only [pairTrace] using ayo e q
      exact ⟨(pC e 2 q).trans
        (congrArg (fun u=> u.map (l5 e 2).toEmbedding) hq.1),eq.symm ▸ hq.2⟩
    have rp: support (j7 e 2 p)= t:= (pC e 2 p).trans
      (congrArg (fun u=> u.map (l5 e 2).toEmbedding) hp.1)
    have mb: m< 2^15:= by
      simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    have ht: orderedMask t 0 1= m:= by
      rw [← rp,gC,Ac e p hf mb]
    have htd : ![e d,e d] ∈ t:= by
      refine Finset.mem_map.mpr ⟨![d,d],hd,?_⟩
      funext i
      have hi: i= (0: Fin 2)∨ i= 1:= (by decide : ∀ j: Fin 2,j= 0∨ j= 1) i
      rcases hi with rfl | rfl <;> rfl
    exact Bq.dJw
      (yZ laws e) (Eb valid e) positive_anchors ht hm reLive htd
  · have hs: lawsMeasure μ 2 {p | support p= s} ≠ 0 :=
      fun h=> live (measure_mono_null (fun _ h' => h'.1) h)
    apply no_diagonal laws valid hs
    intro q hq hEq
    apply hd
    refine ⟨q 0,?_⟩
    have eq : ![q 0,q 0]= q:= by
      apply (finTwoArrowEquiv Col).injective
      exact Prod.ext rfl hEq
    rw [eq]
    exact hq

end P811
end
end
