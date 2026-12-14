import Lean
import LeanPF

open Lean

-- Select imported source modules, including the root. Python also checks exact
-- agreement with the source tree, compiled set and the independently read .ilean files.
private def projectModules (env : Environment) : NameSet :=
  env.header.moduleNames.foldl (fun s n => if (`LeanPF).isPrefixOf n then s.insert n else s) {}

private def names (s : NameSet) : Json :=
  toJson (s.toList.map (·.toString))

private def kind (d : ConstantInfo) : String :=
  match d with
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiomInfo"

-- The transitive trust check does not consult the dependency graph.
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let project := projectModules env
  let mut checked : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless project.contains m do continue
    for d in env.header.moduleData[i]!.constants do
      let deps ← collectAxioms d.name
      for ax in deps do
        unless allowed.contains ax do
          throwError "{d.name} in {m} depends on forbidden dependency {ax}"
      IO.println ("PFA|" ++ (Json.arr #[toJson m.toString, toJson d.name.toString,
        toJson (deps.map (·.toString))]).compress)
      checked := checked + 1
  if checked == 0 then throwError "No LeanPF declarations found"
  logInfo m!"Checked {checked} LeanPF declarations (including generated declarations)."

-- Preserve every imported module record, including duplicate equation lemmas.
-- Emit unfiltered expression references. Names outside the library are counted,
-- not promoted to project nodes. The last list captures kernel metadata that
-- FoldConsts adds for inductive groups, constructors and recursors.
run_cmd do
  let env ← getEnv
  let project := projectModules env
  IO.println ("PFV|" ++ Lean.versionString)
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless project.contains m do continue
    let md := env.header.moduleData[i]!
    IO.println ("PFM|" ++ (Json.arr #[toJson m.toString, toJson md.constants.size,
      toJson (md.imports.map fun imp => imp.module.toString),
      toJson (md.extraConstNames.map (·.toString))]).compress)
    for d in md.constants do
      let typ := d.type.getUsedConstantsAsSet
      let body := (d.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet |>.getD {}
      let links : NameSet := match d with
        | .inductInfo v => .ofList v.ctors
        | .ctorInfo v => ({} : NameSet).insert v.name
        | .recInfo v => .ofList v.all
        | _ => {}
      let row := Json.mkObj [
        ("module", toJson m.toString), ("name", toJson d.name.toString),
        ("label", toJson (privateToUserName d.name).toString),
        ("private", toJson (isPrivateName d.name)), ("kind", toJson (kind d)),
        ("structure", toJson (isStructure env d.name)), ("class", toJson (isClass env d.name)),
        ("instance", toJson (Meta.isInstanceCore env d.name)),
        ("type", names typ), ("value", names body), ("metadata", names links)]
      IO.println ("PFG|" ++ row.compress)

-- Independent check on the merged imported environment. Resolve both endpoints
-- by their owning module instead of filtering declaration names.
run_cmd do
  let env ← getEnv
  let project := projectModules env
  let source? (n : Name) : Option Name := do
    let m := env.header.moduleNames[← env.getModuleIdxFor? n]!
    guard (project.contains m)
    return m
  for (n, d) in env.constants do
    let some m := source? n | continue
    let refs := d.getUsedConstantsAsSet.toList.filter fun r => (source? r).isSome
    let internal (e : Expr) :=
      (e.getUsedConstants.filter (fun r => (source? r).isSome)).map (·.toString)
    let body := (d.value? (allowOpaque := true)).map internal |>.getD #[]
    IO.println ("PFC|" ++ (Json.arr #[toJson m.toString, toJson n.toString,
      toJson (refs.map (·.toString)), toJson (internal d.type), toJson body]).compress)
