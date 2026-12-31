import AlgGroups
import ReductiveReps
import CompleteReducibility
import Papers
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
/-! # Axiom audit for all four libraries

Check every declaration, including private names and generated auxiliaries.
When two modules give the same theorem different proofs, also check the
dependencies in the stored proof that is hidden by the other import.
Only `propext`, `Classical.choice` and `Quot.sound` may occur as axioms.
Run with `lake env lean scripts/AxiomAudit.lean`.
-/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if [`AlgGroups, `ReductiveReps, `CompleteReducibility, `Papers].any (·.isPrefixOf m) then
      let data := env.header.moduleData[i]!
      unless data.constNames == data.constants.map (·.name) do
        throwError "Declaration table mismatch in {m}"
      for c in data.constants do
        if let .axiomInfo _ := c then throwError "Unexpected axiom {c.name} in {m}"
        let some idx := env.getModuleIdxFor? c.name | throwError "Missing origin for {c.name}"
        let deps := if idx.toNat == i then ({} : NameSet) else c.getUsedConstantsAsSet
        for dep in deps.insert c.name do
          let some _ := env.find? dep | throwError "{m} declaration {c.name} requires missing {dep}"
          for ax in ← collectAxioms dep do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{m} declaration {c.name} uses {dep} depending on {ax}"
        n := n + 1
  if n == 0 then throwError "no constants checked"
  logInfo m!"checked {toString n} constants, bad 0"
