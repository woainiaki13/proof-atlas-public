import SeparatedGMM.MachineTrainingConstants
import SeparatedGMM.MachineSchedule

/-! All-history bounds for the public training setup, including its binomial
calculation and exact-real conversions, in the public parameter sR. -/
namespace SeparatedGMM.MachineTrainingCost
open MachineSchedule MachineRankOps

private def literal : Op → ℕ
  | .lit _ n => n | _ => 0

private def grown (o : Op) (T : Expr 1) : Expr 1 :=
  .plus (.nat (literal o+1)) (.plus (.times (.nat 2) T) (.times T T))
private def charge (T : Expr 1) : Expr 1 := .times (.nat 400) ((T.plus (.nat 1)).power 2)

private def opsExpr : List Op → Expr 1 → Expr 1
  | [],_ => .nat 0
  | o::os,T => .plus (charge T) (opsExpr os (grown o T))

private theorem exprBound (L : List Op) (v : ℕ → ℕ) (T : Expr 1) (w : Fin 1 → ℕ)
    (h : ∀ k,v k≤T.eval w) : cost v L≤(opsExpr L T).eval w := by
  induction L generalizing v T with
  | nil => rfl
  | cons o os ih =>
    let t := T.eval w
    have grow (j : ℕ) : o.assign v j≤(grown o T).eval w := by
      unfold Op.assign Machine.write
      change (if j=o.dst then _ else _) ≤ literal o+1+(2*t+t*t)
      split
      · cases o with
        | lit a b => simp [Op.val,literal];omega
        | cp a b => exact (h b).trans (by omega)
        | inc a => change v a+1≤_;have := h a;omega
        | dec a => change v a-1≤_;have := h a;omega
        | plus a b => change v a+v b≤_;have := h a;have := h b;omega
        | times a b c => exact (Nat.mul_le_mul (h b) (h c)).trans (by change t*t≤_;omega)
        | quot a b c => exact ((Nat.div_le_self _ _).trans (h b)).trans (by omega)
      · exact (h _).trans (by omega)
    have bound : o.cost v≤(charge T).eval w := by
      rw [charge,Expr.eval,evalPower]
      change _ ≤ 400*(t+1)^2
      cases o with
      | plus a b => change 32*v b+16≤_;nlinarith only [h b,Nat.zero_le (t*t)]
      | times a b c =>
        have le := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 32 (h c)) 40) (h b)
        change (40+32*v c)*v b+24≤_;nlinarith only [le,Nat.zero_le t,Nat.zero_le (t*t)]
      | quot a b c =>
        have le := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (Nat.add_le_add (h c) (h b))) 120)
          (Nat.add_le_add_right (h b) 1)
        change (32*(v c+v b)+120)*(v b+1)+80≤_;nlinarith only [le,Nat.zero_le t,Nat.zero_le (t*t)]
      | _ => change 8≤_;nlinarith only [Nat.zero_le t,Nat.zero_le (t*t)]
    exact Nat.add_le_add bound (ih _ _ grow)

def publicExpr : Expr 1 :=
  let T : Expr 1 := .var 0
  let q := T.times T
  let plus (u v : Expr 1) := u.plus v
  let prod (u v : Expr 1) := u.times v
  let c := fun (n : ℕ) => (Expr.nat n : Expr 1)
  let divCost (a b : Expr 1) := plus (prod (plus (prod (c 32) (plus b a)) (c 120)) (plus a (c 1))) (c 64)
  let logCost := plus (prod (plus (prod (plus (prod (c 32) (plus (c 2) T)) (c 120)) (plus T (c 1))) (c 104)) T) (c 40)
  let binStep := plus (plus (plus (c 16) (plus (prod (plus (c 40) (prod (c 32) T)) T) (c 24))) (divCost q T)) (c 8)
  let bin := plus (plus (c 32) (prod (plus binStep (c 24)) T)) (c 8)
  let realCost := plus (prod (c 6) (plus (prod (c 32) T) (c 48))) (c 416)
  plus (plus (plus (plus (plus (plus (c 16) (divCost T T)) logCost) (opsExpr MachineRankSchedule.degrees T)) bin)
    (opsExpr MachineRankSchedule.finish T)) realCost

private theorem publicBound (p k z T : ℕ) (pT : p≤T) (kT : k≤T) (zT : z≤T)
    (nT : PhaseBudget.depth z≤T) (anT : PhaseBudget.aspect*PhaseBudget.depth z≤T)
    (sumT : (p/4+p/4)+MachineRankSchedule.degreeValue (PhaseBudget.depth z) (RankCost.gridExponent p PhaseBudget.aspect (PhaseBudget.depth z))≤T)
    (fT : MachineRankBinomial.value (p/4+p/4) (MachineRankSchedule.degreeValue (PhaseBudget.depth z)
      (RankCost.gridExponent p PhaseBudget.aspect (PhaseBudget.depth z)))≤T)
    (wT : (MachineTrainingConstants.schedule p k z).width≤T) :
    MachineTrainingConstants.cap p k z≤publicExpr.eval ![T] := by
  let n := PhaseBudget.depth z
  let den := PhaseBudget.aspect*n
  let r := p/4
  let g := Nat.log 2 (p/den)
  let D := r+r
  let l := MachineRankSchedule.degreeValue n g
  let F := MachineRankBinomial.value D l
  have ltT : l≤T := by change D+l≤T at sumT;omega
  have Dl : D+l≤T := sumT
  have ft : F≤T := fT
  have rt : r≤T := (Nat.div_le_self _ _).trans pT
  have qt := (Nat.div_le_self p den).trans pT
  have gt : g≤T := (Nat.log_le_self 2 _).trans qt
  have degrees := exprBound MachineRankSchedule.degrees
    (fun j => if j=1030 then n else if j=1042 then r else if j=1219 then g else 0) (.var 0) ![T] (by
      intro j;dsimp only [Expr.eval,Matrix.cons_val_zero];split_ifs <;> omega)
  have finish := exprBound MachineRankSchedule.finish
    (fun j => if j=1030 then n else if j=1 then k else if j=1224 then F else 0) (.var 0) ![T] (by
      intro j;dsimp only [Expr.eval,Matrix.cons_val_zero];split_ifs <;> omega)
  have bin : MachineRankBinomial.cap D l ≤ 32+
      (16+((40+32*T)*T+24)+((32*(T+T*T)+120)*(T*T+1)+64)+8+24)*T+8 := by
    dsimp only [MachineRankBinomial.cap,MachineRankBinomial.stepCap]
    change 32+(16+((40+32*F)*(D+l)+24)+((32*(l+(D+l)*F)+120)*((D+l)*F+1)+64)+8+24)*l+8≤_
    gcongr
  have log : MachineFloorLog.cap (p/den)≤((32*(2+T)+120)*(T+1)+104)*T+40 := by
    unfold MachineFloorLog.cap MachineFloorLog.stepCap;gcongr
  have dv : MachineRankSchedule.inputCost p den≤(32*(T+T)+120)*(T+1)+64 := by unfold MachineRankSchedule.inputCost;gcongr
  have rad : MachineTrainingRadii.cap n r (MachineTrainingConstants.schedule p k z).width z ≤ 6*(32*T+48)+416 := by
    unfold MachineTrainingRadii.cap;change r≤T at rt;change n≤T at nT;omega
  change 16+MachineRankSchedule.inputCost p den+MachineFloorLog.cap (p/den)+MachineRankSchedule.degreeCost n r g+
    MachineRankBinomial.cap D l+MachineRankSchedule.finishCost n k F+MachineTrainingRadii.cap n r (MachineTrainingConstants.schedule p k z).width z≤_
  dsimp only [publicExpr,Expr.eval,Matrix.cons_val_zero]
  dsimp only [MachineRankSchedule.degreeCost,MachineRankSchedule.finishCost]
  omega

/-- A universal polynomial in sR for every promised high-dimensional public
header, uniformly over all observed training arrays and every Gaussian tape. -/
theorem polynomial : ∃ C e : ℕ, ∀ p k s R, 3≤k → p≤k → k≤s → 1≤R → ProjectedCoarse.high p s R →
    MachineTrainingConstants.cap p k (ProjectedCoarse.z s R)≤C*(2*(s*R))^e := by
  obtain ⟨B,e,poly⟩ := polynomialBound publicExpr
  let c := TrainingSchedule.degreeConstant 1
  let a := PhaseBudget.aspect
  let e₀ := 1024*(RankCost.rankExponent c a+4)
  let K := 2^50
  refine ⟨B*K^e,e₀*e,?_⟩
  intro p k s R hk hpk hks hr hi
  let P := s*R
  let z := ProjectedCoarse.z s R
  let n := PhaseBudget.depth z
  let den := a*n
  let r := p/4
  let h := RankCost.gridExponent p a n
  let l := MachineRankSchedule.degreeValue n h
  let M := (MachineTrainingConstants.schedule p k z).width
  let W := (2*P)^e₀
  have sP : s≤P := Nat.le_mul_of_pos_right _ hr
  have kP := hks.trans sP
  have pP := hpk.trans kP
  have pos : 1<P := by omega
  have bp : 1≤2*P := by omega
  have expPos : 1≤e₀ := by dsimp [e₀];omega
  have PW : P≤W := (by omega : P≤2*P).trans (le_self_pow bp (by omega : e₀≠0))
  have zP : z≤P := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self.le)
  have zW := zP.trans PW
  have nW : n≤1024*W := Nat.mul_le_mul_left 1024 zW
  have hW : h≤W := (Nat.log_le_self 2 _).trans ((Nat.div_le_self p _).trans (pP.trans PW))
  have dW : r+r≤W := (by omega : p/4+p/4≤p).trans (pP.trans PW)
  have degW : l≤c*n+h := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have large : 2*(a*(1024*Nat.clog 2 P))≤p := by
    exact (Nat.mul_le_mul_right _ (by decide : 2≤PhaseBudget.cutoff)).trans hi
  have MW : M≤W := by
    have bound := RankCost.scheduled_rank_polynomial (C:=c) (A:=a) (C₀:=1024) (by decide) (by decide) pos hpk kP large
    simpa only [M,MachineTrainingConstants.schedule,TrainingSchedule.schedule,TrainingSchedule.width,
      W,e₀,c,a,PhaseBudget.depth,z,ProjectedCoarse.z,P,two_mul] using bound
  have bF : MachineRankBinomial.value (r+r) l≤M := by
    change (r+r+l).choose l ≤ 2*k^2*((r+r+l).choose l)+2
    have le : 1≤2*k^2 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
    have e := Nat.mul_le_mul_right ((r+r+l).choose l) le
    simp only [one_mul] at e
    omega
  have Kpos : 1≤K := by decide
  have WK : W≤K*W := Nat.le_mul_of_pos_left _ Kpos
  have nK : n≤K*W := nW.trans (Nat.mul_le_mul_right _ (by decide : 1024≤K))
  have dnK : PhaseBudget.aspect*PhaseBudget.depth z≤K*W := by
    calc a*n ≤ a*(1024*W) := Nat.mul_le_mul_left _ nW
         _ = (a*1024)*W := (Nat.mul_assoc _ _ _).symm
         _ ≤ _ := Nat.mul_le_mul_right _ (by decide : a*1024≤K)
  have Dl : r+r+l≤K*W := by
    have cn := Nat.mul_le_mul_left c nW
    have enough : (c*1024+2)*W≤K*W := Nat.mul_le_mul_right _ (by decide)
    nlinarith only [dW,degW,cn,hW,enough]
  have inputs := publicBound p k z (K*W) ((pP.trans PW).trans WK) ((kP.trans PW).trans WK)
    (zW.trans WK) nK dnK Dl ((bF.trans MW).trans WK) (MW.trans WK)
  have one : 1≤K*W := (bp.trans (le_self_pow bp (by omega : e₀≠0))).trans WK
  have step := poly (K*W) ![K*W] one (fun i => by fin_cases i;rfl)
  calc _ ≤ _ := inputs.trans step
       _ = (B*K^e)*(2*(s*R))^(e₀*e) := by simp [W,P,Nat.mul_pow,pow_mul,Nat.mul_assoc]

/-- Rows per level, graph panel size and number of training levels obey a
single polynomial bound in the public parameter. -/
theorem countsPolynomial : ∃ C e : ℕ, ∀ p k s R, 3≤k → p≤k → k≤s → 1≤R →
    let z := ProjectedCoarse.z s R
    PhaseBudget.batch z+PhaseBudget.panel s p z+PhaseBudget.depth z≤C*(2*(s*R))^e := by
  let e := 1024*(TrainingSchedule.sweepExponent PhaseBudget.aspect 1+4+1)
  refine ⟨10000,e+2,?_⟩
  intro p k s R hk pk ks hr z
  let P := s*R
  have sP : s≤P := Nat.le_mul_of_pos_right _ hr
  have pP := (pk.trans ks).trans sP
  have pos : 1<P := by omega
  have zP : z≤P := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 Nat.lt_two_pow_self.le
  have nP : PhaseBudget.depth z≤1024*P := Nat.mul_le_mul_left _ zP
  have batch : PhaseBudget.batch z≤(2*P)^e := TrainingSchedule.rowsPolynomial pos
  have panel : PhaseBudget.panel s p z≤8*P*(P+1024*P) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 sP) (Nat.add_le_add pP nP)
  have one : 1≤(2*P)^e := Nat.one_le_pow _ _ (by omega)
  have two : 1≤(2*P)^2 := Nat.one_le_pow _ _ (by omega)
  have ebase : (2*P)^e≤(2*P)^e*(2*P)^2 := Nat.le_mul_of_pos_right _ two
  have area : (2*P)^2≤(2*P)^e*(2*P)^2 := Nat.le_mul_of_pos_left _ one
  change _≤10000*(2*P)^(e+2)
  rw [pow_add];nlinarith only [batch,panel,nP,ebase,area,show P≤P^2 from le_self_pow (by omega) (by decide)]

end SeparatedGMM.MachineTrainingCost
