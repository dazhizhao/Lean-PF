import Lean
import LeanPF

/-! Export the expression stream identified by verification/freeze.json.
After building, run lake env lean scripts/Expressions.lean and compare the
SHA-256 of output/expressions.txt. Each imported project declaration has a
fresh structural index shared by its type and optional value. The last
line of each record includes the owner, name, universe parameters and
root indices. The output depends on the pinned Lean representation. -/

open Lean

private abbrev S := ExprStructMap Nat
private partial def record (out : IO.FS.Handle) (e : Expr) : StateT S IO Nat := do
  if let some n := (← get).get? ⟨e⟩ then return n
  let info ← match e with
    | .bvar n => pure s!"b {n}"
    | .fvar n => pure s!"f {repr n}"
    | .mvar n => pure s!"m {repr n}"
    | .sort u => pure s!"s {repr u}"
    | .const n us => pure s!"c {repr n} {repr us}"
    | .app f x => pure s!"a {← record out f} {← record out x}"
    | .lam n d b i => pure s!"l {repr n} {← record out d} {← record out b} {repr i}"
    | .forallE n d b i => pure s!"p {repr n} {← record out d} {← record out b} {repr i}"
    | .letE n t v b k => pure s!"v {repr n} {← record out t} {← record out v} {← record out b} {k}"
    | .lit l => pure s!"t {repr l}"
    | .mdata d b => pure s!"d {repr d} {← record out b}"
    | .proj n i b => pure s!"j {repr n} {i} {← record out b}"
  let idx := (← get).size
  modify (·.insert e idx)
  out.putStrLn s!"{idx} {info}"
  return idx

private def exportAll (out : IO.FS.Handle) (env : Environment) : StateT S IO Unit := do
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`LeanPF).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constants do
      set ({} : S)
      let t ← record out c.type
      let b ← (c.value? (allowOpaque := true)).mapM (record out)
      out.putStrLn s!"DECL {repr m} {repr c.name} {repr c.levelParams} {t} {repr b}"

run_cmd do
  IO.FS.createDirAll "output"
  let out ← IO.FS.Handle.mk "output/expressions.txt" .write
  let _ ← (exportAll out (← getEnv)).run {}
  out.flush
