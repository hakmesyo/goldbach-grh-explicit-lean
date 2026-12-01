import Goldbach.Final

/-! faz5_M8pre prereg (f) and (e): checks of `Goldbach/Final.lean` and of `norm_Tcal_le_cert` (not part of the library).

Run from `code/lean`: `lake env lean ../scripts/m8pre_final_check.lean > <run>/final_check.txt`.
* `#print axioms` of `final_theoremA`, `final_corollaryC`;
* `FINALCONSTS <name> [..]`: the `Goldbach.*` constants occurring in the (unreduced) type of the theorem;
* `FINALDEFEQ <name> ok=..`: `Meta.isDefEq` of the type with `Goldbach.TheoremA_used` (resp. `CorollaryC_used`);
* `#check` of the two final theorems and of `norm_Tcal_le_cert` (after the `hvp` removal). -/

open Lean Meta Elab Command in
elab "#m8pre_final_consts " n:ident : command => do
  let env ← getEnv
  let name := n.getId
  match env.find? name with
  | some ci =>
    let cs := ci.type.getUsedConstants.filter (fun c => (`Goldbach).isPrefixOf c)
    let sorted := (cs.toList.eraseDups.toArray.qsort (fun a b => a.toString < b.toString)).toList
    logInfo m!"FINALCONSTS {name} [{String.intercalate ", " (sorted.map toString)}]"
  | none => logInfo m!"FINALCONSTS {name} missing"

open Lean Meta Elab Command in
elab "#m8pre_final_defeq " n:ident " ~ " m:ident : command => do
  let env ← getEnv
  match env.find? n.getId, env.find? m.getId with
  | some a, some _ =>
    let ok ← liftTermElabM do
      isDefEq a.type (mkConst m.getId)
    logInfo m!"FINALDEFEQ {n.getId} ok={ok}"
  | _, _ => logInfo m!"FINALDEFEQ {n.getId} ok=missing"

#check @Goldbach.Final.final_theoremA
#check @Goldbach.Final.final_corollaryC
#m8pre_final_consts Goldbach.Final.final_theoremA
#m8pre_final_consts Goldbach.Final.final_corollaryC
#m8pre_final_defeq Goldbach.Final.final_theoremA ~ Goldbach.TheoremA_used
#m8pre_final_defeq Goldbach.Final.final_corollaryC ~ Goldbach.CorollaryC_used
#print axioms Goldbach.Final.final_theoremA
#print axioms Goldbach.Final.final_corollaryC
#check @Goldbach.Analytic.LowOrder.norm_Tcal_le_cert
#print axioms Goldbach.Analytic.LowOrder.norm_Tcal_le_cert
#print axioms Goldbach.Analytic.LowOrder.norm_Tcal_le_cert_nohyp
#print axioms Goldbach.Analytic.LowOrder.varpi_nonneg
