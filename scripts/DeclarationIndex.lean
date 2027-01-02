import AlgGroups
import ReductiveReps
import CompleteReducibility
import Papers
import Lean.PrettyPrinter
import Lean.DocString
import Lean.Meta.Instances
import Lean.DeclarationRange

/-! # Read public declarations from the compiled libraries

Run `lake env lean -j1 -DElab.async=false scripts/DeclarationIndex.lean`, then `python3 scripts/build_docs.py`.
The output is local to the build directory. This file is separate from the libraries.
-/

open Lean Elab Command
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

private def label (env : Environment) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo d => if d.hints.isAbbrev then "abbrev" else "definition"
  | .inductInfo d =>
    if isClass env d.name then "class" else if isStructure env d.name then "structure"
    else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".lake/declarations.jsonl" .write
  let mut modules := #[]
  let inProject := fun (n : Name) =>
    [`AlgGroups, `ReductiveReps, `CompleteReducibility, `Papers].any (·.isPrefixOf n)
  let localOrigins ← IO.mkRef ({} : NameSet)
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless inProject m do
      continue
    modules := modules.push m.toString
    let data := env.header.moduleData[i]!
    liftTermElabM do
      for c in data.constants do
        let n := c.name
        if isPrivateName n || n.isInternalDetail then continue
        -- Use Lean's preferred origin for ranges, but keep the other imports searchable.
        let some idx := env.getModuleIdxFor? n | throwError "Missing origin for {n}"
        -- Dependencies can generate the same congruence lemma. In that case
        -- index the first project occurrence, without a foreign source range.
        let owned := inProject env.header.moduleNames[idx.toNat]!
        if idx.toNat != i && (owned || (← localOrigins.get).contains n) then
          out.putStrLn (Json.mkObj [("shared", toJson n.toString),
            ("module", toJson m.toString)]).compress
          continue
        unless owned do localOrigins.modify (·.insert n)
        let kind := if ← Meta.isInstance n then "instance" else label env c
        let line := (← findDeclarationRanges? n).map (·.selectionRange.pos.line)
        let doc := (← findSimpleDocString? env n).getD ""
        let sig ← Core.withCurrHeartbeats do PrettyPrinter.ppSignature n
        let row := Json.mkObj [("module", toJson m.toString), ("name", toJson n.toString),
          ("line", toJson (if owned then line else none)), ("kind", toJson kind),
          ("signature", toJson (sig.fmt.pretty 92)), ("doc", toJson (if owned then doc else ""))]
        out.putStrLn row.compress
  -- A truncated run must not produce a plausible partial site.
  out.putStrLn (Json.mkObj [("modules", toJson modules)]).compress
  out.flush
