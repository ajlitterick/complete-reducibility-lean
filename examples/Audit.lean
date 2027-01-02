import Examples
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! # Check the declarations of the downstream examples

Run `lake env lean Audit.lean` in this directory after `lake build`.
Each subject file must be represented in the aggregate import.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut files : Nat := 0
  for p in ← System.FilePath.readDir "Examples" do
    if p.fileName.endsWith ".lean" then
      let m := Name.str `Examples (p.fileName.dropEnd 5).toString
      unless env.header.moduleNames.contains m do throwError "Missing import {m}"
      files := files + 1
  if files == 0 then throwError "No example files"
  let mut n : Nat := 0
  let mut modules : Nat := 0
  let mut extra : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Examples).isPrefixOf m then
      modules := modules + 1
      let data := env.header.moduleData[i]!
      if m != `Examples && data.constants.isEmpty then throwError "Empty example {m}"
      unless data.constNames == data.constants.map (·.name) do
        throwError "Declaration table mismatch in {m}"
      for c in data.constants do
        if let .axiomInfo _ := c then throwError "Unexpected axiom {c.name} in {m}"
        let some idx := env.getModuleIdxFor? c.name | throwError "Missing origin for {c.name}"
        -- A shared name can retain its first index but resolve to another proof.
        let some resolved := env.find? c.name | throwError "Missing declaration {c.name}"
        let secondary := idx.toNat != i || resolved != c
        if secondary then extra := extra + 1
        let deps := if secondary then c.getUsedConstantsAsSet else ({} : NameSet)
        for dep in deps.insert c.name do
          let some _ := env.find? dep | throwError "{m} declaration {c.name} requires missing {dep}"
          for ax in ← collectAxioms dep do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{m} declaration {c.name} uses {dep} depending on {ax}"
        n := n + 1
  if modules != files + 1 then throwError "Unexpected number of modules"
  logInfo m!"Checked {n} declarations in {files} examples, {extra} entries separately."
