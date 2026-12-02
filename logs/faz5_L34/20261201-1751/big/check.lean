import Goldbach
import Goldbach.Pilot.GammaDecay
import Goldbach.Pilot.Landau
import Goldbach.Pilot.LowerBoundL
import Goldbach.Pilot.Parseval
import Goldbach.Pilot.RectResidue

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

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
noncomputable def L34B_00_C_A : ℝ :=  311 / 100
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
noncomputable def L34B_01_TheoremA_used : Prop :=
  GRHHyp → D1_used → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
noncomputable def L34B_02_CorollaryC_used : Prop :=
  GRHHyp → D1_used → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
noncomputable def L34B_03_TheoremA_final : Prop :=
  GRHHyp → D1_BMOR → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
noncomputable def L34B_04_CorollaryC_final : Prop :=
  GRHHyp → D1_BMOR → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_05_mainTheorem : Prop :=
  GRH → D1_BMOR → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_06_corollary : Prop :=
  GRH → D1_BMOR → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Final
noncomputable def L34B_07_final_theoremA : Prop :=
  Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW →
      ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
        (Goldbach.E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach.Final
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Final
noncomputable def L34B_08_final_corollaryC : Prop :=
  Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW → Goldbach.BinaryGoldbachUpTo (4 * 10 ^ 18) →
      ∀ X : ℕ, 4 ≤ X →
        (Goldbach.E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3
end Goldbach.Final
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Analytic.LowOrder
noncomputable def L34B_09_theoremA_used_holds : Prop :=
  Goldbach.TheoremA_used
end Goldbach.Analytic.LowOrder
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Analytic.LowOrder
noncomputable def L34B_10_corollaryC_used_holds : Prop :=
  Goldbach.CorollaryC_used
end Goldbach.Analytic.LowOrder
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace StatementBridge
noncomputable def L34B_11_mainTheorem_holds : Prop :=
  Statement.mainTheorem
end StatementBridge
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace StatementBridge
noncomputable def L34B_12_corollary_holds : Prop :=
  Statement.corollary
end StatementBridge
end

section  -- L34: isolates file-level `open`s of this block from the next block
open Set Real
namespace Goldbach.Analytic.LowOrder
section
open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Cert.Estar Goldbach.Analytic
open scoped ArithmeticFunction.omega
noncomputable def L34B_13_Splus_bound : Prop :=
  ∀ {N t u : ℝ} (hN : Nst ≤ N) (ht0 : 1 / (Box.kapU * √N) ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ Box.cbarU / t) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N),
  xq N ^ 3 * (√(t * Box.kapU * Box.lamU) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) *
        Zhat (t * Box.kapU * √N) (Real.arctan u)) + LamLow N q ≤ Splus N
end
end Goldbach.Analytic.LowOrder
end

section  -- L34: isolates file-level `open`s of this block from the next block
open Set Filter Topology
namespace Goldbach.Analytic
section
open Goldbach.Cert
set_option maxHeartbeats 3200000 in
noncomputable def L34B_14_lemmaU_main : Prop :=
  ∀ {N t u : ℝ} (hN : Box.NstarU ≤ N) (ht0 : 1 / (Box.kapU * √N) ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ Box.cbarU / t),
  √(t * Box.kapU * Box.lamU) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) * Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
      Sharp.a1Val Box.n0D1 * Real.log N + Sharp.a0Val
end
end Goldbach.Analytic
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Cert.Sharp
open Goldbach.Cert Real
noncomputable def L34B_15_C_le_C_A : Prop :=
  C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))
    (Kp (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11))) Nterm ≤ Goldbach.C_A
end Goldbach.Cert.Sharp
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach.Cert.Sharp
open Goldbach.Cert Real
noncomputable def L34B_16_C_le_C_I : Prop :=
  C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))
    (Kp (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11))) Nterm ≤ (776861545863 / 250000000000 : ℝ)
end Goldbach.Cert.Sharp
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_17_GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_18_IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
open Classical in
noncomputable def L34B_19_E (X : ℕ) : ℕ :=
  ((Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ IsSumOfTwoPrimes n)).card
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_20_BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → IsSumOfTwoPrimes n
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_21_bmorZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.LFunction χ ρ = 0}
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_22_zeroCountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bmorZeroSet χ T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_23_bwZeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_24_zeroCountZeta (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bwZeroSet T, analyticOrderNatAt riemannZeta ρ
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_25_bmorEll (q : ℕ) (T : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_26_D1_BMOR : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      (bmorEll q T ≤ 1567 / 1000 → zeroCountL χ T = 0) ∧
      (1567 / 1000 < bmorEll q T →
        ‖((zeroCountL χ T : ℝ) : ℂ) -
            ((((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) : ℝ) : ℂ)
              - χ (-1) / 4)‖
          ≤ 22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2)
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Statement
open Complex
noncomputable def L34B_27_D2_BW : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    |(zeroCountZeta T : ℝ) - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ 14 / 125 * Real.log T + 12567 / 100000 * Real.log (Real.log T) + 377417 / 100000
end Statement
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_28_bmorZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.LFunction χ ρ = 0}
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_29_zeroCountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bmorZeroSet χ T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_30_bwZeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_31_zeroCountZeta (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bwZeroSet T, analyticOrderNatAt riemannZeta ρ
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_32_bmorEll (q : ℕ) (T : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_33_D1_BMOR : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      (bmorEll q T ≤ 1567 / 1000 → zeroCountL χ T = 0) ∧
      (1567 / 1000 < bmorEll q T →
        ‖((zeroCountL χ T : ℝ) : ℂ) -
            ((((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) : ℝ) : ℂ)
              - χ (-1) / 4)‖
          ≤ 22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2)
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_34_D1_used : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      ((zeroCountL χ T : ℝ) ≤
        max 0 ((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) + 1 / 4 +
          (22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2))) ∧
      (1567 / 1000 < bmorEll q T →
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) - 1 / 4 -
            (22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2) ≤
          (zeroCountL χ T : ℝ))
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_35_D2_BW : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    |(zeroCountZeta T : ℝ) - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ 14 / 125 * Real.log T + 12567 / 100000 * Real.log (Real.log T) + 377417 / 100000
end Goldbach
end

section  -- L34: isolates file-level `open`s of this block from the next block
namespace Goldbach
open Complex
noncomputable def L34B_36_BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → IsSumOfTwoPrimes n
end Goldbach
end

#l34_eqv value Goldbach.C_A Goldbach.L34B_00_C_A
#l34_eqv value Goldbach.TheoremA_used Goldbach.L34B_01_TheoremA_used
#l34_eqv value Goldbach.CorollaryC_used Goldbach.L34B_02_CorollaryC_used
#l34_eqv value Goldbach.TheoremA_final Goldbach.L34B_03_TheoremA_final
#l34_eqv value Goldbach.CorollaryC_final Goldbach.L34B_04_CorollaryC_final
#l34_eqv value Statement.mainTheorem Statement.L34B_05_mainTheorem
#l34_eqv value Statement.corollary Statement.L34B_06_corollary
#l34_eqv type Goldbach.Final.final_theoremA Goldbach.Final.L34B_07_final_theoremA
#l34_eqv type Goldbach.Final.final_corollaryC Goldbach.Final.L34B_08_final_corollaryC
#l34_eqv type Goldbach.Analytic.LowOrder.theoremA_used_holds Goldbach.Analytic.LowOrder.L34B_09_theoremA_used_holds
#l34_eqv type Goldbach.Analytic.LowOrder.corollaryC_used_holds Goldbach.Analytic.LowOrder.L34B_10_corollaryC_used_holds
#l34_eqv type StatementBridge.mainTheorem_holds StatementBridge.L34B_11_mainTheorem_holds
#l34_eqv type StatementBridge.corollary_holds StatementBridge.L34B_12_corollary_holds
#l34_eqv type Goldbach.Analytic.LowOrder.Splus_bound Goldbach.Analytic.LowOrder.L34B_13_Splus_bound
#l34_eqv type Goldbach.Analytic.lemmaU_main Goldbach.Analytic.L34B_14_lemmaU_main
#l34_eqv type Goldbach.Cert.Sharp.C_le_C_A Goldbach.Cert.Sharp.L34B_15_C_le_C_A
#l34_eqv type Goldbach.Cert.Sharp.C_le_C_I Goldbach.Cert.Sharp.L34B_16_C_le_C_I
#l34_eqv value Statement.GRH Statement.L34B_17_GRH
#l34_eqv value Statement.IsSumOfTwoPrimes Statement.L34B_18_IsSumOfTwoPrimes
#l34_eqv value Statement.E Statement.L34B_19_E
#l34_eqv value Statement.BinaryGoldbachUpTo Statement.L34B_20_BinaryGoldbachUpTo
#l34_eqv value Statement.bmorZeroSet Statement.L34B_21_bmorZeroSet
#l34_eqv value Statement.zeroCountL Statement.L34B_22_zeroCountL
#l34_eqv value Statement.bwZeroSet Statement.L34B_23_bwZeroSet
#l34_eqv value Statement.zeroCountZeta Statement.L34B_24_zeroCountZeta
#l34_eqv value Statement.bmorEll Statement.L34B_25_bmorEll
#l34_eqv value Statement.D1_BMOR Statement.L34B_26_D1_BMOR
#l34_eqv value Statement.D2_BW Statement.L34B_27_D2_BW
#l34_eqv value Goldbach.bmorZeroSet Goldbach.L34B_28_bmorZeroSet
#l34_eqv value Goldbach.zeroCountL Goldbach.L34B_29_zeroCountL
#l34_eqv value Goldbach.bwZeroSet Goldbach.L34B_30_bwZeroSet
#l34_eqv value Goldbach.zeroCountZeta Goldbach.L34B_31_zeroCountZeta
#l34_eqv value Goldbach.bmorEll Goldbach.L34B_32_bmorEll
#l34_eqv value Goldbach.D1_BMOR Goldbach.L34B_33_D1_BMOR
#l34_eqv value Goldbach.D1_used Goldbach.L34B_34_D1_used
#l34_eqv value Goldbach.D2_BW Goldbach.L34B_35_D2_BW
#l34_eqv value Goldbach.BinaryGoldbachUpTo Goldbach.L34B_36_BinaryGoldbachUpTo

#l34_jprime Goldbach.Cert.Sharp.C_le_C_A Goldbach.C_A

#l34_axioms Goldbach.Final.final_theoremA Goldbach.Final.final_corollaryC StatementBridge.mainTheorem_holds StatementBridge.corollary_holds Goldbach.Cert.Sharp.C_le_C_A Goldbach.Cert.Sharp.C_le_C_I Goldbach.Analytic.lemmaU_main Goldbach.Cert.Box.LSlo_le Goldbach.Cert.Box.bAz_sub_cstar_neg Goldbach.Cert.Box.betaT1_neg Goldbach.Cert.Box.log_e1_cbar_t1_le Goldbach.Cert.Box.ElowU_le Goldbach.Cert.Box.EhighU_le Goldbach.Cert.Box.gZI_le Goldbach.Cert.Box.gD_le Goldbach.Cert.Box.a0I_segment_le Goldbach.Cert.Box.a0I_curve_le Goldbach.Cert.Box.A0I_le_A0 Goldbach.Cert.Sharp.enc_a0Val_I Goldbach.Cert.Sharp.enc_a0Val_I' Goldbach.Cert.Sharp.enc_s_I Goldbach.Cert.Sharp.enc_Kp_I Goldbach.Cert.Sharp.C_formula_bounds_le_I Goldbach.Cert.Sharp.enc_a0Val Goldbach.Cert.Sharp.a0Val_eq_def Goldbach.Analytic.Zhat_le_splitS Goldbach.Analytic.LowOrder.Splus_bound Goldbach.TheoremA_used Goldbach.CorollaryC_used Goldbach.Analytic.LowOrder.theoremA_used_holds Goldbach.Analytic.LowOrder.corollaryC_used_holds Goldbach.Elementary.theoremA_used_of_propKstar Goldbach.Cert.Estar.propKstar_numeric Goldbach.Cert.Estar.propKstar_numeric_full Goldbach.Cert.Sharp.C_le_C_A_v13_of_step2b Goldbach.theoremA_final_iff Goldbach.theoremA_used_iff Goldbach.C_A6sharp_le_C_A_v13 Goldbach.C_A6sharp_coarse_le_C_A_v13 Goldbach.C_A_v13_sub_A6sharp_coarse Goldbach.C_A_le_C_A_v11 Goldbach.C_A_le_C_A_v13 Goldbach.Cert.Sharp.C_le_C_A_of_step2b Goldbach.C_A6sharp_le_C_A Goldbach.C_A6sharp_coarse_le_C_A Goldbach.C_A_sub_A6sharp_coarse

#l34_type Goldbach.Final.final_theoremA Goldbach.Final.final_corollaryC Goldbach.Analytic.LowOrder.theoremA_used_holds Goldbach.Analytic.LowOrder.corollaryC_used_holds StatementBridge.mainTheorem_holds StatementBridge.corollary_holds Goldbach.Analytic.LowOrder.Splus_bound Goldbach.Analytic.lemmaU_main Goldbach.Cert.Sharp.C_le_C_A Goldbach.Cert.Sharp.C_le_C_I

#l34_value Goldbach.C_A Goldbach.TheoremA_used Goldbach.CorollaryC_used Goldbach.TheoremA_final Goldbach.CorollaryC_final Statement.mainTheorem Statement.corollary Statement.GRH Statement.IsSumOfTwoPrimes Statement.E Statement.BinaryGoldbachUpTo Statement.bmorZeroSet Statement.zeroCountL Statement.bwZeroSet Statement.zeroCountZeta Statement.bmorEll Statement.D1_BMOR Statement.D2_BW Goldbach.bmorZeroSet Goldbach.zeroCountL Goldbach.bwZeroSet Goldbach.zeroCountZeta Goldbach.bmorEll Goldbach.D1_BMOR Goldbach.D1_used Goldbach.D2_BW Goldbach.BinaryGoldbachUpTo

#l34_axscan
