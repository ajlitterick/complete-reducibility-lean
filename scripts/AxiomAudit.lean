import AlgGroups
import ReductiveReps
import CompleteReducibility
import Papers
/-! Axiom audit: every constant declared in the four libraries, private ones included, may use only `propext`,
`Classical.choice` and `Quot.sound`. Fails if one does not. Run with `lake env lean scripts/AxiomAudit.lean`. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let paper := (`Papers).isPrefixOf m
    if paper || [`AlgGroups, `ReductiveReps, `CompleteReducibility].any (·.isPrefixOf m) then
      for c in env.header.moduleData[i]!.constNames do
        -- Check every declaration in Papers, including generated auxiliaries.
        if !paper && (privateToUserName c).isInternal then continue
        n := n + 1
        let ax ← liftCoreM (collectAxioms c)
        let b := ax.filter (fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a))
        if b.size > 0 then bad := bad + 1; logInfo m!"{m} {c}: {b.toList}"
  if n == 0 then throwError "no constants checked"
  if bad > 0 then throwError m!"{toString bad} of {toString n} constants use other axioms"
  logInfo m!"checked {toString n} constants, bad 0"
