import Goldbach

/-! Declaration dump for faz5_M8pre (comment-only round + `Final.lean` + `hvp` removal); cp of
`docfix_decl_dump.lean` with the main-name list of the M8pre prereg (d).

Run from `code/lean`: `M8PRE_OUT=<file> lake env lean ../scripts/m8pre_decl_dump.lean > <signatures file>`.
Writes, for every constant whose defining module is `Goldbach` or `Goldbach.*`, one line
`<name> <kind> <hash of type> <hash of value or -> <module>`, sorted by name, to `$M8PRE_OUT`.
Docstrings are stored outside the type/value, so a comment-only change leaves every line unchanged.
Then prints the statements of the ten main names of prereg (d) and `norm_Tcal_le_cert`. Not part of the library. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := mods[i.toNat]!
      if m == `Goldbach || (`Goldbach).isPrefixOf m then
        let kind := match ci with
          | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "AXIOM"
          | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
          | .recInfo _ => "rec" | .quotInfo _ => "quot"
        let v := match ci.value? (allowOpaque := true) with
          | some e => toString e.hash | none => "-"
        out := out.push s!"{n} {kind} {ci.type.hash} {v} {m}"
    | none => pure ()
  let sorted := out.qsort (· < ·)
  let path := (← IO.getEnv "M8PRE_OUT").getD "m8pre_decl_dump.txt"
  IO.FS.writeFile path (String.intercalate "\n" sorted.toList ++ "\n")
  IO.println s!"declarations dumped: {sorted.size}"

set_option pp.all false
#print Goldbach.TheoremA_used
#print Goldbach.CorollaryC_used
#print Goldbach.GRHHyp
#print Goldbach.D1_used
#print Goldbach.D2_BW
#print Goldbach.D1_BMOR
#print Goldbach.E
#print Goldbach.Elementary.PropKstar_analytic
#print Goldbach.C_A
#print Goldbach.X0_A
#check @Goldbach.Analytic.LowOrder.theoremA_used_holds
#check @Goldbach.Analytic.LowOrder.corollaryC_used_holds
#check @Goldbach.Analytic.LowOrder.propKstar_analytic_holds
#check @Goldbach.Analytic.LowOrder.norm_Tcal_le_cert_nohyp
