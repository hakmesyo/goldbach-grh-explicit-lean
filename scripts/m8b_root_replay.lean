/-
Phase 5 M8b: kernel replay of exactly ONE module, for the root module `Goldbach`.

Why not `leanchecker Goldbach`: without `--fresh`, leanchecker (toolchain v4.35.0,
src/lean/LeanChecker.lean, `checkOlean`) selects every module whose name has the target as a
prefix (`target.isPrefixOf m`), so `leanchecker Goldbach` would replay all 129 Goldbach modules
as parallel tasks in one process (the bulk call that M8b forbids).

`replayFromImports` below is a verbatim copy of LeanChecker.lean lines 17-40 of that toolchain
(the function leanchecker runs per module). The only additions: search path initialisation as in
`checkOlean`, a printout of the number of constants replayed, and exit code 0/1.
Usage (from code/lean):  lake env lean --run ../scripts/m8b_root_replay.lean <Module>
-/
import Lean.CoreM
import Lean.Replay

open Lean

unsafe def replayFromImports (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private)
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- Collect constants from last ("most private") part, which subsumes all prior ones
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  IO.println s!"M8B_ROOT parts={parts.size} imports={mod.imports.size} new_constants={newConstants.size}"
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | do IO.eprintln "exactly one module name expected"; return 2
  initSearchPath (← findSysroot)
  let m := arg.toName
  IO.println s!"replaying {m} (m8b_root_replay: single module, no prefix expansion)"
  try
    replayFromImports m
    IO.println s!"M8B_ROOT_OK {m}"
    return 0
  catch e =>
    IO.eprintln s!"m8b_root_replay found a problem in {m}: {e}"
    return 1
