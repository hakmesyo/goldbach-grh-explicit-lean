/-! Phase 5 M8c-mini: declaration fingerprint (template; not a module of the library).

`code/scripts/m8c_mini_util.py mkfp` appends this text to a copy of `Goldbach/Statement.lean` (old or new version)
followed by `#m8cmini_fp here`, or puts it after `import Goldbach.Statement` followed by
`#m8cmini_fp Goldbach.Statement`. The command prints, for every constant whose name has root component `Statement`
(of the current file for `here`, of the imported module otherwise), sorted by name, one line
  M8CMINI_FP <TAB> name <TAB> kind <TAB> universe parameters <TAB> type id <TAB> value id <TAB> node table
The node table is the expression DAG of type and value with shared subterms numbered once (hash-consing with
`Expr` equality, which ignores binder names): each node is `bvar i`, `fvar n`, `mvar n`, `sort l`, `const n [ls]`,
`app i j`, `lam bi i j`, `pi bi i j`, `let i j k`, `nat v`, `str s`, `mdata i`, `proj S k i` (i, j, k node ids).
Every constant name, universe level, de Bruijn index, binder kind and literal is in the table; binder names and
metadata contents are not. It also prints
  M8CMINI_PP <TAB> name <TAB> type|value <TAB> pretty-printed expression (newlines replaced by spaces)
for `Statement.mainTheorem` and `Statement.corollary`. Doc-strings and declaration ranges are not part of the
output: two versions of the file that differ only in comments give identical output. -/

open Lean in
partial def m8cminiSer (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let some i := (← get).1.get? e then return i
  let s ← match e with
    | .bvar i => pure s!"bvar {i}"
    | .fvar f => pure s!"fvar {f.name}"
    | .mvar m => pure s!"mvar {m.name}"
    | .sort l => pure s!"sort {l}"
    | .const n ls => pure s!"const {n} {ls}"
    | .app f a => do
        let i ← m8cminiSer f
        let j ← m8cminiSer a
        pure s!"app {i} {j}"
    | .lam _ t b bi => do
        let i ← m8cminiSer t
        let j ← m8cminiSer b
        pure s!"lam {repr bi} {i} {j}"
    | .forallE _ t b bi => do
        let i ← m8cminiSer t
        let j ← m8cminiSer b
        pure s!"pi {repr bi} {i} {j}"
    | .letE _ t v b _ => do
        let i ← m8cminiSer t
        let j ← m8cminiSer v
        let k ← m8cminiSer b
        pure s!"let {i} {j} {k}"
    | .lit (.natVal v) => pure s!"nat {v}"
    | .lit (.strVal v) => pure s!"str {repr v}"
    | .mdata _ b => do
        let i ← m8cminiSer b
        pure s!"mdata {i}"
    | .proj S k b => do
        let i ← m8cminiSer b
        pure s!"proj {S} {k} {i}"
  let (m, a) ← get
  set (m.insert e a.size, a.push s)
  return a.size

open Lean Elab Command in
elab "#m8cmini_fp " src:ident : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  if src.getId == `here then
    names := env.constants.map₂.foldl (fun acc n _ => acc.push n) #[]
  else
    match env.getModuleIdx? src.getId with
    | some idx => names := env.header.moduleData[idx.toNat]!.constNames
    | none => IO.println s!"M8CMINI_FP_MISSING\t{src.getId}"
  let sel := (names.filter (fun n => n.getRoot == `Statement)).qsort (fun a b => a.toString < b.toString)
  IO.println s!"M8CMINI_FP_COUNT\t{src.getId}\t{sel.size}"
  for n in sel do
    if let some ci := env.find? n then
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
      let act : StateM (Std.HashMap Expr Nat × Array String) (Nat × Int) := do
        let t ← m8cminiSer ci.type
        match ci.value? (allowOpaque := true) with
        | some v => do
            let w ← m8cminiSer v
            pure (t, (w : Int))
        | none => pure (t, -1)
      let ((t, v), (_, tbl)) := act.run ({}, #[])
      IO.println s!"M8CMINI_FP\t{n}\t{kind}\t{ci.levelParams}\t{t}\t{v}\t{String.intercalate ";" tbl.toList}"
  for n in [`Statement.mainTheorem, `Statement.corollary] do
    if let some ci := env.find? n then
      let t ← liftTermElabM <| Meta.ppExpr ci.type
      IO.println s!"M8CMINI_PP\t{n}\ttype\t{(toString t).replace "\n" " "}"
      if let some e := ci.value? then
        let f ← liftTermElabM <| Meta.ppExpr e
        IO.println s!"M8CMINI_PP\t{n}\tvalue\t{(toString f).replace "\n" " "}"
    else
      IO.println s!"M8CMINI_PP\t{n}\tmissing"
