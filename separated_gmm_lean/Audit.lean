import SeparatedGMM
import Lean.Util.CollectAxioms

/-! Kernel dependency audit, including private theorems and generated definitions from
all modules in the library. A primary theorem must have type `UniformRecovery`. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theorems := 0
  let mut solutions : Array Name := #[]
  let mut refutations : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`SeparatedGMM).isPrefixOf modName do continue
    names := names.push name
    if info matches .thmInfo _ then
      theorems := theorems + 1
    if ← liftTermElabM <| Meta.isDefEq info.type (mkConst ``SeparatedGMM.UniformRecovery) then
      solutions := solutions.push name
    if ← liftTermElabM <| Meta.isDefEq info.type (mkApp (mkConst ``Not) (mkConst ``SeparatedGMM.UniformRecovery)) then
      refutations := refutations.push name
    if info matches .axiomInfo _ then throwError "Project axiom: {name}"
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved transitive proof dependency: {ax}"
  logInfo m!"Checked {names.size} local declarations ({theorems} theorem declarations, including generated lemmas)."
  logInfo m!"Transitive axioms: {st.axioms}."
  if refutations.isEmpty then
    logInfo "No project declaration proves the negation of SeparatedGMM.UniformRecovery."
  else logInfo m!"Refutation(s) of uniform recovery: {refutations}."
  if solutions.isEmpty then
    if (← IO.getEnv "SEPARATED_GMM_REQUIRE_MAIN") == some "1" then
      throwError "Missing proof of SeparatedGMM.UniformRecovery."
    logInfo "No project declaration proves SeparatedGMM.UniformRecovery."
  else logInfo m!"Population-wide recovery theorem(s): {solutions}."
