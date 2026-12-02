/-! faz5_L34 mechanical checks — BODY (not a module of the library).

`code/scripts/faz5_L34_util.py mkcheck` writes a check file = import header + this body + generated base declarations
+ invocation lines (definitions.md Sürüm 1.5d; Sürüm 1.5b d′(ii); critic 20261201-1600 L34 brief). The same body is used
for the dry tests and for the record. Every output line starts with a tag; fields are separated by TAB.

* `L34_EQV`    kind (`type`|`value`), target, base, `eqv=` structural equality (`Expr.eqv`, after replacing every
  proof subterm by a marker applied to its type, see `l34NormM`) of the target's type (kind `type`) or value (kind `value`) with the
  VALUE of the base definition, `type_eqv=` (kind `value` only: declared types), `levels_ok=` (no universe parameters
  on either side), `eqv_raw=` (information: `Expr.eqv` without normalisation), `ok=`; or `MISSING` / `NOEXPR`.
* `L34_JPRIME` name, `binders=` number of `forallTelescope` binders of the type, `le=` result is `LE.le _ _ _ _`,
  `rhs_const=` its last argument is `Expr.const <C> []`, `ok=`.
* `L34_AXIOMS` name, sorted `Lean.collectAxioms` (the traversal of `#print axioms`), or `MISSING`.
* `L34_AXSCAN` scanned constants, constants whose axioms are not ⊆ {propext, Classical.choice, Quot.sound}, constants of
  kind `axiomInfo`; scope: every constant whose module is `Goldbach` or `Goldbach.*` (plus, for `#l34_axscan_here`, the
  constants declared in the checked file itself); `pilot=` the number of scanned constants whose module is
  `Goldbach.Pilot.*` (the check file imports the Pilot modules; definitions.md Sürüm 1.5f). `L34_AXBAD` / `L34_AXDECL`
  list the offending constants.
* `L34_TYPE`, `L34_VALUE` (information only): pretty-printed with an explicit width, `fmt.pretty 100000` (critic T3:
  `toString fmt` ignores `format.width`); newlines → spaces. -/

open Lean Meta Elab Command

def l34Std : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def l34pp (e : Expr) : CommandElabM String := do
  let fmt ← liftTermElabM <| ppExpr e
  return (fmt.pretty 100000).replace "\n" " "

elab "#l34_type " ns:ident* : command => do
  let env ← getEnv
  for n in ns do
    match env.find? n.getId with
    | some ci => IO.println s!"L34_TYPE\t{n.getId}\tforall={ci.type.isForall}\t{← l34pp ci.type}"
    | none => IO.println s!"L34_TYPE\t{n.getId}\tMISSING"

elab "#l34_value " ns:ident* : command => do
  let env ← getEnv
  for n in ns do
    match env.find? n.getId with
    | some ci =>
      match ci.value? (allowOpaque := false) with
      | some v => IO.println s!"L34_VALUE\t{n.getId}\t{← l34pp v}"
      | none => IO.println s!"L34_VALUE\t{n.getId}\tNOVALUE"
    | none => IO.println s!"L34_VALUE\t{n.getId}\tMISSING"

/-- Proof subterms are not part of the comparison (proof irrelevance). Reason: the `Nat.AtLeastTwo` argument of a
numeral is a proof that Lean abstracts into an auxiliary constant named after the declaration that created it
(`Goldbach.C_A._proof_1`), or keeps inline, so a re-elaborated statement never has the same proof constants. Before
`Expr.eqv` every subterm that is a proof (`Meta.isProof`, binders opened by `Meta.transform`) is replaced by a marker
applied to its (instantiated) TYPE; all other subterms are compared structurally. The raw `Expr.eqv` is printed as
`eqv_raw=` (information). -/
def l34NormM (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if (← Meta.isProof x) then
      let ty ← instantiateMVars (← Meta.inferType x)
      return .done (mkApp (mkConst `_l34_proof) ty)
    else
      return .continue)

elab "#l34_eqv " k:ident t:ident b:ident : command => do
  let env ← getEnv
  let kind := k.getId.toString
  match env.find? t.getId, env.find? b.getId with
  | some ct, some cb =>
    let tgt? : Option Expr := if kind == "type" then some ct.type else ct.value? (allowOpaque := false)
    match tgt?, cb.value? (allowOpaque := false) with
    | some te, some be =>
      let te ← liftTermElabM <| instantiateMVars te
      let be ← liftTermElabM <| instantiateMVars be
      let raw := te.eqv be
      let (eq, tyEq) ← liftTermElabM do
        let eq := (← l34NormM te).eqv (← l34NormM be)
        let tyEq ← if kind == "value" then do
            let a ← l34NormM ct.type
            let b ← l34NormM cb.type
            pure (a.eqv b)
          else pure true
        return (eq, tyEq)
      let lvl := ct.levelParams.isEmpty && cb.levelParams.isEmpty
      let kindOk := kind == "type" || kind == "value"
      IO.println s!"L34_EQV\t{kind}\t{t.getId}\t{b.getId}\teqv={eq}\ttype_eqv={tyEq}\tlevels_ok={lvl}\teqv_raw={raw}\tok={eq && tyEq && lvl && kindOk}"
    | _, _ => IO.println s!"L34_EQV\t{kind}\t{t.getId}\t{b.getId}\tNOEXPR"
  | _, _ => IO.println s!"L34_EQV\t{kind}\t{t.getId}\t{b.getId}\tMISSING"

elab "#l34_jprime " t:ident c:ident : command => do
  let env ← getEnv
  match env.find? t.getId, env.find? c.getId with
  | some ci, some _ =>
    let (n, isLe, rhsOk) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let isLe := body.isAppOfArity ``LE.le 4
      let rhsOk := isLe && (body.getArg! 3).eqv (Expr.const c.getId [])
      return (xs.size, isLe, rhsOk)
    IO.println s!"L34_JPRIME\t{t.getId}\tbinders={n}\tle={isLe}\trhs_const={rhsOk}\tok={n == 0 && isLe && rhsOk}"
  | _, _ => IO.println s!"L34_JPRIME\t{t.getId}\tMISSING"

elab "#l34_axioms " ns:ident* : command => do
  let env ← getEnv
  for n in ns do
    if env.contains n.getId then
      let ax ← collectAxioms n.getId
      let sorted := (ax.qsort (fun a b => a.toString < b.toString)).toList.map toString
      IO.println s!"L34_AXIOMS\t{n.getId}\t[{String.intercalate ", " sorted}]"
    else
      IO.println s!"L34_AXIOMS\t{n.getId}\tMISSING"

def l34AxScan (includeHere : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut nScan := 0
  let mut nBad := 0
  let mut nAx := 0
  let mut nPilot := 0
  let all := env.constants.map₁.toList ++ env.constants.map₂.toList
  for (n, ci) in all do
    let modName? : Option Name := (env.getModuleIdxFor? n).map fun i => mods[i.toNat]!
    let inScope := match modName? with
      | some m => m == `Goldbach || (`Goldbach).isPrefixOf m
      | none => includeHere
    if inScope then
      nScan := nScan + 1
      if (modName?.map fun m => (`Goldbach.Pilot).isPrefixOf m).getD false then
        nPilot := nPilot + 1
      match ci with
      | .axiomInfo _ =>
        nAx := nAx + 1
        IO.println s!"L34_AXDECL\t{n}\t{modName?.getD `_this_file}"
      | _ => pure ()
      let axs ← collectAxioms n
      let bad := axs.filter (fun a => !(l34Std.contains a))
      if bad.size > 0 then
        nBad := nBad + 1
        IO.println s!"L34_AXBAD\t{n}\t{bad.toList}"
  IO.println s!"L34_AXSCAN\t{nScan}\t{nBad}\t{nAx}\tinclude_this_file={includeHere}\tpilot={nPilot}"

elab "#l34_axscan" : command => l34AxScan false

elab "#l34_axscan_here" : command => l34AxScan true

set_option pp.oneline false
