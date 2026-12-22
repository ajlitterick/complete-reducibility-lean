import Mathlib
import AlgGroups
import ReductiveReps
import CompleteReducibility
/-! Temporary audit script. Prints tab-separated records. -/
open Lean Elab Command Meta

def isLib (m : Name) : Bool := [`AlgGroups, `ReductiveReps, `CompleteReducibility].any (·.isPrefixOf m)

partial def stripLams : Expr → Nat → Expr × Nat
  | .lam _ _ b _, n => stripLams b (n+1)
  | .mdata _ e, n => stripLams e n
  | e, n => (e, n)

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let lines : IO.Ref (Array String) ← IO.mkRef #[]
  let out (s : String) : CommandElabM Unit := lines.modify (·.push s)
  -- library constants
  let mut lib : Array (Name × Name × ConstantInfo) := #[]
  for i in [0:mods.size] do
    if isLib mods[i]! then
      for ci in env.header.moduleData[i]!.constants do
        lib := lib.push (mods[i]!, ci.name, ci)
  -- uses, from other constants of the library
  let mut used : NameSet := {}
  for (_, n, ci) in lib do
    for c in ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[]) do
      if c != n then used := used.insert c
  let isReal (n : Name) : CommandElabM Bool := do
    if (privateToUserName n).isInternal then return false
    if (env.getProjectionFnInfo? n).isSome then return false
    if (← findDeclarationRanges? n).isNone then return false
    return true
  let mut byType : Std.HashMap Expr (Array Name) := {}
  for (m, n, ci) in lib do
    unless ← isReal n do continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
      | .opaqueInfo _ => "opaque" | _ => "other"
    if kind == "ctor" || kind == "other" then continue
    let inst := isInstanceCore env n
    let simp := (← liftCoreM (getSimpTheorems)).isLemma (.decl n)
    let priv := isPrivateName n
    let u := privateToUserName n
    let ln := match ← findDeclarationRanges? n with | some r => r.range.pos.line | none => 0
    out s!"DECL\t{m}\t{u}\t{kind}\tused={used.contains n}\tinst={inst}\tsimp={simp}\tpriv={priv}\tline={ln}"
    if kind == "theorem" then byType := byType.insert ci.type ((byType.getD ci.type #[]).push n)
    -- wrappers
    if let some v := ci.value? (allowOpaque := true) then
      let (b, k) := stripLams v 0
      if let .const f _ := b.getAppFn then
        if b.getAppArgs == (Array.range k).map (fun i => .bvar (k-1-i)) && k > 0 then
          out s!"ALIAS\t{m}\t{u}\t{f}\tline={ln}"
    -- instances about Mathlib only
    if inst && !(ci.type.getUsedConstants.any fun c => match env.getModuleIdxFor? c with | some i => isLib mods[i]! | none => false) then
      out s!"GLOBALINST\t{m}\t{u}\tline={ln}\tpriv={priv}"
    if simp && !(ci.type.getUsedConstants.any fun c => match env.getModuleIdxFor? c with | some i => isLib mods[i]! | none => false) then
      out s!"GLOBALSIMP\t{m}\t{u}\tline={ln}"
  for (_, ns) in byType do
    if ns.size > 1 then
      let ms := ns.map fun n => match env.getModuleIdxFor? n with | some i => s!"{mods[i]!}:{privateToUserName n}" | none => ""
      out s!"SAMETYPE\t{"\t".intercalate ms.toList}"
  -- restatements of Mathlib
  for i in [0:mods.size] do
    if isLib mods[i]! || (`Lean).isPrefixOf mods[i]! then continue
    for ci in env.header.moduleData[i]!.constants do
      if let .thmInfo t := ci then
        if let some ns := byType[t.type]? then
          for n in ns do out s!"INMATHLIB\t{privateToUserName n}\t{ci.name}\t{mods[i]!}"
  IO.FS.writeFile "env_audit.tsv" ("\n".intercalate (← lines.get).toList)
  logInfo m!"records: {(← lines.get).size}"
