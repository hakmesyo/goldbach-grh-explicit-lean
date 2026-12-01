import Goldbach.Statement
import Goldbach.StatementBridge
import Goldbach.BoxSharpParams
import Goldbach.Final

/-! Phase 5 M8c mechanical checks (not part of the library; see results/faz5_M8c/<run>/prereg.md).

Run from `code/lean`: `lake env lean ../scripts/m8c_checks.lean > <run>/checks.txt`.
Every output line starts with a tag `M8C_...`; fields are separated by TAB.

Closures. For a set of root constants, the closure follows, transitively, the constants occurring in
* the type of every constant;
* the value of definitions and opaque constants; the constructors of inductive types;
* the value (proof) of theorems ONLY in the "full" closure (the "statement" closure skips proofs: by proof
  irrelevance they cannot change what a statement means).
(This is the traversal of `Lean.CollectAxioms`, with the proof edge switchable.) The module of each constant is
read from `env.getModuleIdxFor?`.

Lines:
* `M8C_STMT_IMPORTS`  imports of module `Goldbach.Statement` (from its module data);
* `M8C_STMT_CONST`    every constant of module `Goldbach.Statement` (name, kind);
* `M8C_STMT_CLOSURE`  for the statement closure and the full closure of all constants of `Goldbach.Statement`:
                      size, number of constants whose name has root component `Goldbach`, number of constants
                      from a module whose name starts with `Goldbach` other than `Goldbach.Statement`;
* `M8C_STMT_CLOSURE_BAD` each such offending constant (expected: none);
* `M8C_NEGCTRL_CLOSURE` the same counts for the statement closure of `Goldbach.Final.final_theoremA`
                      (negative control: must be > 0);
* `M8C_AXIOMS`        `Lean.collectAxioms` of the bridge theorems and the Box/Sharp equalities;
* `M8C_TYPECONST`     whether the type of `mainTheorem_holds` / `corollary_holds` is exactly the constant
                      `Statement.mainTheorem` / `Statement.corollary`;
* `M8C_FT_SIZE`, `M8C_FT_CONST` full closure of `Goldbach.Final.final_theoremA`: size, and every constant from a
                      module whose name starts with `Goldbach` (module, kind, name);
* `M8C_FC_SIZE`       size and Goldbach count of the full closure of `Goldbach.Final.final_corollaryC`;
* `M8C_BS_TYPE`       the types of the Box/Sharp equalities (pretty-printed). -/

open Lean Meta Elab Command

def m8cKind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

def m8cModOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def m8cClosure (env : Environment) (roots : Array Name) (proofs : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut next : Array Name := ci.type.getUsedConstants
      match ci with
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .opaqueInfo v => next := next ++ v.value.getUsedConstants
      | .thmInfo v => if proofs then next := next ++ v.value.getUsedConstants
      | .inductInfo v => next := next ++ v.ctors.toArray
      | _ => pure ()
      for m in next do
        if !seen.contains m then todo := todo.push m
  return seen

def m8cIsGoldbachName (n : Name) : Bool := n.getRoot == `Goldbach

def m8cIsGoldbachModule (m : Name) : Bool := m.getRoot == `Goldbach

elab "#m8c_statement_checks" : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Goldbach.Statement
    | IO.println "M8C_STMT_IMPORTS\tmissing"
  let md := env.header.moduleData[idx.toNat]!
  IO.println s!"M8C_STMT_IMPORTS\t{String.intercalate "," (md.imports.toList.map (fun i => toString i.module))}"
  let mut consts : Array Name := #[]
  for n in md.constNames do
    consts := consts.push n
  let sconsts := consts.qsort (fun a b => a.toString < b.toString)
  for n in sconsts do
    if let some ci := env.find? n then
      IO.println s!"M8C_STMT_CONST\t{n}\t{m8cKind ci}"
  for (label, proofs) in [("statement", false), ("full", true)] do
    let cl := m8cClosure env sconsts proofs
    let mut nG := 0
    let mut nM := 0
    let mut bad : Array String := #[]
    for c in cl.toList do
      let m := m8cModOf env c
      let gname := m8cIsGoldbachName c
      let gmod := m8cIsGoldbachModule m && m != `Goldbach.Statement
      if gname then nG := nG + 1
      if gmod then nM := nM + 1
      if gname || gmod then bad := bad.push s!"{c}\t{m}"
    IO.println s!"M8C_STMT_CLOSURE\t{label}\tsize={cl.size}\tgoldbach_names={nG}\tgoldbach_modules_other={nM}"
    for b in bad do
      IO.println s!"M8C_STMT_CLOSURE_BAD\t{label}\t{b}"
  -- negative control: the statement closure of a development theorem does contain Goldbach constants
  let cl := m8cClosure env #[`Goldbach.Final.final_theoremA] false
  let mut nG := 0
  let mut nM := 0
  for c in cl.toList do
    if m8cIsGoldbachName c then nG := nG + 1
    let m := m8cModOf env c
    if m8cIsGoldbachModule m && m != `Goldbach.Statement then nM := nM + 1
  IO.println s!"M8C_NEGCTRL_CLOSURE\tGoldbach.Final.final_theoremA\tstatement\tsize={cl.size}\tgoldbach_names={nG}\tgoldbach_modules_other={nM}"

elab "#m8c_axioms " ns:ident* : command => do
  for n in ns do
    let ax ← liftCoreM <| collectAxioms n.getId
    let sorted := (ax.qsort (fun a b => a.toString < b.toString)).toList.map toString
    IO.println s!"M8C_AXIOMS\t{n.getId}\t[{String.intercalate ", " sorted}]"

elab "#m8c_typeconst " n:ident " = " m:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some ci => IO.println s!"M8C_TYPECONST\t{n.getId}\t{m.getId}\tok={ci.type == mkConst m.getId}"
  | none => IO.println s!"M8C_TYPECONST\t{n.getId}\t{m.getId}\tok=missing"

elab "#m8c_full_closure " tag:ident n:ident " list " b:ident : command => do
  let env ← getEnv
  let cl := m8cClosure env #[n.getId] true
  let mut rows : Array String := #[]
  let mut nMathlib := 0
  for c in cl.toList do
    let m := m8cModOf env c
    if m.getRoot == `Mathlib then nMathlib := nMathlib + 1
    if m8cIsGoldbachModule m then
      let k := match env.find? c with | some ci => m8cKind ci | none => "?"
      rows := rows.push s!"{m}\t{k}\t{c}"
  let srows := rows.qsort (· < ·)
  IO.println s!"M8C_{tag.getId}_SIZE\t{n.getId}\tsize={cl.size}\tgoldbach_module_consts={srows.size}\tmathlib_consts={nMathlib}"
  if b.getId == `yes then
    for r in srows do
      IO.println s!"M8C_{tag.getId}_CONST\t{r}"

elab "#m8c_type " n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some ci =>
    let fmt ← liftTermElabM <| ppExpr ci.type
    IO.println s!"M8C_BS_TYPE\t{n.getId}\t{(toString fmt).replace "\n" " "}"
  | none => IO.println s!"M8C_BS_TYPE\t{n.getId}\tmissing"

#m8c_statement_checks
#m8c_typeconst StatementBridge.mainTheorem_holds = Statement.mainTheorem
#m8c_typeconst StatementBridge.corollary_holds = Statement.corollary
#m8c_axioms StatementBridge.mainTheorem_holds StatementBridge.corollary_holds StatementBridge.E_eq
  StatementBridge.grh_iff StatementBridge.d1_iff StatementBridge.d2_iff StatementBridge.bg_iff
  StatementBridge.isSumOfTwoPrimes_iff
  Goldbach.BoxSharpParams.kapU_eq_kap Goldbach.BoxSharpParams.lamU_eq_lam Goldbach.BoxSharpParams.NstarU_eq_Nst
  Goldbach.BoxSharpParams.kapmU_eq_kapm Goldbach.BoxSharpParams.cbarU_eq_cbar
  Goldbach.Final.final_theoremA Goldbach.Final.final_corollaryC
#m8c_type Goldbach.BoxSharpParams.kapU_eq_kap
#m8c_type Goldbach.BoxSharpParams.lamU_eq_lam
#m8c_type Goldbach.BoxSharpParams.NstarU_eq_Nst
#m8c_type Goldbach.BoxSharpParams.kapmU_eq_kapm
#m8c_type Goldbach.BoxSharpParams.cbarU_eq_cbar
#m8c_full_closure FT Goldbach.Final.final_theoremA list yes
#m8c_full_closure FC Goldbach.Final.final_corollaryC list no

#print axioms StatementBridge.mainTheorem_holds
#print axioms StatementBridge.corollary_holds
