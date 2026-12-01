/-
Faz 5 Lean round 1.4a (definitions.md Sürüm 1.4a): `#print axioms` for every declaration of the Lean files changed or
added in this round (each once) and regressions; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_14a_axioms_gen.py). Generated; do not edit by hand.
-/
import Goldbach.Elementary.Chebyshev
import Goldbach.Analytic.M3bExtra
import Goldbach.Analytic.LeftEdgeExtra
import Goldbach.Analytic.L11
import Goldbach.Analytic.Certified
import Goldbach.Analytic.ZetaConj
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.Check14a

/-- `Goldbach` is a prefix of the name. -/
def isG (n : Name) : Bool := (`Goldbach).isPrefixOf n

/-- The final codomain of a type is `Prop`. -/
partial def isPropValued : Expr → Bool
  | .forallE _ _ b _ => isPropValued b
  | .mdata _ e => isPropValued e
  | .sort .zero => true
  | _ => false

/-- The binder types of a ∀-telescope. -/
partial def binderTypes : Expr → List Expr
  | .forallE _ t b _ => t :: binderTypes b
  | .mdata _ e => binderTypes e
  | _ => []

/-- Transitive closure through `Goldbach.*` definitions whose type ends in `Prop` (type and value), and through the
types of all other `Goldbach.*` constants. -/
partial def closure (env : Environment) : List Name → NameSet → NameSet
  | [], vis => vis
  | c :: cs, vis =>
    if vis.contains c then closure env cs vis else
    let vis := vis.insert c
    if !isG c then closure env cs vis else
    match env.find? c with
    | some (.defnInfo d) =>
      if isPropValued d.type then
        closure env (d.value.getUsedConstants.toList ++ d.type.getUsedConstants.toList ++ cs) vis
      else closure env (d.type.getUsedConstants.toList ++ cs) vis
    | some ci => closure env (ci.type.getUsedConstants.toList ++ cs) vis
    | none => closure env cs vis

/-- Start set of HYPCHECK: constants of the whole type; for a definition whose type ends in `Prop`, also of its value. -/
def startConsts (ci : ConstantInfo) : List Name :=
  match ci with
  | .defnInfo d =>
    if isPropValued d.type then d.type.getUsedConstants.toList ++ d.value.getUsedConstants.toList
    else d.type.getUsedConstants.toList
  | c => c.type.getUsedConstants.toList

/-- Deep closure: every `Goldbach.*` constant through type and value (theorem proofs included). -/
partial def deep (env : Environment) : List Name → NameSet → NameSet
  | [], vis => vis
  | c :: cs, vis =>
    if vis.contains c then deep env cs vis else
    let vis := vis.insert c
    if !isG c then deep env cs vis else
    match env.find? c with
    | some ci =>
      let v := match ci.value? (allowOpaque := true) with
        | some e => e.getUsedConstants.toList
        | none => []
      deep env (ci.type.getUsedConstants.toList ++ v ++ cs) vis
    | none => deep env cs vis

/-- The type is literally `Goldbach.D1_BMOR → Goldbach.D1_used`. -/
def isBridgeType : Expr → Bool
  | .forallE _ (.const a []) (.const b []) _ => a == `Goldbach.D1_BMOR && b == `Goldbach.D1_used
  | _ => false

/-- Replace the constant `Goldbach.D1_BMOR` by `Goldbach.D1_used`. -/
def swapD1 (e : Expr) : Expr :=
  e.replace fun x => if x.isConstOf `Goldbach.D1_BMOR then some (.const `Goldbach.D1_used []) else none

def checkNames : List Name := [
  `Goldbach.TheoremA_used,
  `Goldbach.CorollaryC_used,
  `Goldbach.Elementary.theoremA_used_of_propKstar,
  `Goldbach.Elementary.corollaryC_used_of_propKstar,
  `Goldbach.Elementary.PropKstar_analytic,
  `Goldbach.Elementary.PropKstar_sharp,
  `Goldbach.Elementary.propKstar_of_sharp,
  `Goldbach.Analytic.summable_Zchi,
  `Goldbach.corollaryC_used_of_theoremA_used,
  `Goldbach.theoremA_used_iff,
  `Goldbach.Analytic.D1_two_sided,
  `Goldbach.Analytic.D1_upper,
  `Goldbach.Analytic.lemmaW3_gt_one,
  `Goldbach.Analytic.lemmaW3,
  `Goldbach.Analytic.zeroCountL_le_NplusD1_branch,
  `Goldbach.Analytic.zeroCountL_le_NplusD1,
  `Goldbach.Analytic.zeroCountL_le_growth,
  `Goldbach.Analytic.norm_zeroSum_le,
  `Goldbach.Analytic.Zchi_le_Zplusq,
  `Goldbach.Analytic.Zchi_le_Zhat,
  `Goldbach.Analytic.norm_R0_one_le_Zhat,
  `Goldbach.Analytic.norm_R0_one_le_Rcal,
  `Goldbach.Analytic.norm_R0_one_le_R1,
  `Goldbach.Analytic.norm_R0_le_Zhat,
  `Goldbach.Analytic.norm_R0_le_Rcal,
  `Goldbach.Analytic.explicit_formula_of_L11_statement,
  `Goldbach.Analytic.R0_one_eq_of_L11_statement,
  `Goldbach.Analytic.norm_R0_one_le_cert,
  `Goldbach.Analytic.norm_R0_one_le_cert_q1,
  `Goldbach.Analytic.explicit_formula_of_inputs,
  `Goldbach.Analytic.summable_zeroTerm,
  `Goldbach.Analytic.explicit_formula,
  `Goldbach.Analytic.R0_one_eq,
  `Goldbach.Analytic.signedWindow_count_le,
  `Goldbach.Analytic.bigWindow_count_le,
  `Goldbach.Analytic.lemmaHprime_sign,
  `Goldbach.Analytic.lemmaHprime,
  `Goldbach.Analytic.explicit_formula_of_L11,
  `Goldbach.Analytic.norm_R0_one_le,
  `Goldbach.Analytic.norm_R0_le,
  `Goldbach.Analytic.R0_one_eq_of_L11,
  `Goldbach.Analytic.explicit_formula_certified,
  `Goldbach.Analytic.R0_one_eq_certified,
  `Goldbach.Analytic.norm_R0_one_le_cert_certified,
  `Goldbach.Analytic.norm_R0_one_le_cert_q1_certified,
  `Goldbach.Analytic.norm_R0_one_le_Zhat_certified,
  `Goldbach.Analytic.norm_R0_one_le_Rcal_certified,
  `Goldbach.Analytic.norm_R0_le_Rcal_certified,
  `Goldbach.Analytic.norm_R0_one_le_R1_certified,
  `Goldbach.Analytic.norm_R0_le_Zhat_certified,
  `Goldbach.TheoremA_final,
  `Goldbach.CorollaryC_final,
  `Goldbach.Elementary.theoremA_of_propKstar,
  `Goldbach.Elementary.corollaryC_of_propKstar,
  `Goldbach.D1_BMOR_imp_D1_used,
  `Goldbach.theoremA_final_iff,
  `Goldbach.corollaryC_of_theoremA,
  `Goldbach.theoremA_final_of_used,
  `Goldbach.corollaryC_final_of_used,
  `Goldbach.Analytic.zeroMult_one_conj,
  `Goldbach.Analytic.achi_one_eq_Zchi]

def deepNames : List Name := [
  `Goldbach.TheoremA_used,
  `Goldbach.CorollaryC_used,
  `Goldbach.Elementary.theoremA_used_of_propKstar,
  `Goldbach.Elementary.corollaryC_used_of_propKstar,
  `Goldbach.corollaryC_used_of_theoremA_used,
  `Goldbach.Analytic.summable_Zchi,
  `Goldbach.Analytic.explicit_formula_certified,
  `Goldbach.Analytic.R0_one_eq_certified,
  `Goldbach.Analytic.norm_R0_one_le_cert_certified,
  `Goldbach.Analytic.norm_R0_one_le_cert_q1_certified,
  `Goldbach.Analytic.norm_R0_one_le_Zhat_certified,
  `Goldbach.Analytic.norm_R0_one_le_Rcal_certified,
  `Goldbach.Analytic.norm_R0_le_Rcal_certified,
  `Goldbach.Analytic.norm_R0_one_le_R1_certified,
  `Goldbach.Analytic.norm_R0_le_Zhat_certified]

def hasL11 (cl : NameSet) : Bool :=
  cl.contains `Goldbach.Analytic.L11_statement || cl.contains `Goldbach.Analytic.L11Hyp

#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in checkNames do
    match env.find? n with
    | none => logInfo m!"HYPCHECK {n} found=false bmor=false used=false l11=false"
    | some ci =>
      let cl := closure env (startConsts ci) {}
      logInfo m!"HYPCHECK {n} found=true bmor={cl.contains `Goldbach.D1_BMOR} used={cl.contains `Goldbach.D1_used} l11={hasL11 cl}"
  for n in deepNames do
    match env.find? n with
    | none => logInfo m!"DEEPCHECK {n} found=false bmor=false"
    | some ci =>
      let v := match ci.value? (allowOpaque := true) with
        | some e => e.getUsedConstants.toList
        | none => []
      let cl := deep env (ci.type.getUsedConstants.toList ++ v) {}
      logInfo m!"DEEPCHECK {n} found=true bmor={cl.contains `Goldbach.D1_BMOR}"
  let all := env.constants.fold (fun (acc : Array Name) n ci =>
    if isG n && !n.isInternal then
      if (closure env (startConsts ci) {}).contains `Goldbach.D1_BMOR then acc.push n else acc
    else acc) #[]
  let all := all.qsort (fun a b => a.toString < b.toString)
  for n in all do
    logInfo m!"ALLBMOR {n}"
  logInfo m!"ALLBMOR_COUNT {all.size}"
  logInfo m!"COE instCoeD1BMORD1used found={env.contains `Goldbach.instCoeD1BMORD1used}"
  match env.find? `Goldbach.TheoremA_final, env.find? `Goldbach.TheoremA_used with
  | some (.defnInfo a), some (.defnInfo b) =>
    logInfo m!"STMTEQ Goldbach.TheoremA_used ok={swapD1 a.value == b.value && a.type == b.type}"
  | _, _ => logInfo m!"STMTEQ Goldbach.TheoremA_used ok=false"
  match env.find? `Goldbach.CorollaryC_final, env.find? `Goldbach.CorollaryC_used with
  | some (.defnInfo a), some (.defnInfo b) =>
    logInfo m!"STMTEQ Goldbach.CorollaryC_used ok={swapD1 a.value == b.value && a.type == b.type}"
  | _, _ => logInfo m!"STMTEQ Goldbach.CorollaryC_used ok=false"
  match env.find? `Goldbach.D1_BMOR_imp_D1_used with
  | some ci => logInfo m!"BRIDGE_TYPE ok={isBridgeType ci.type}"
  | none => logInfo m!"BRIDGE_TYPE ok=false"
  match env.find? `Goldbach.Cert.Sharp.C_le_C_A with
  | some ci => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n={(binderTypes ci.type).length}"
  | none => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n=missing"

end Goldbach.Check14a

-- Goldbach/Hypotheses.lean: 10
#print axioms Goldbach.bmorZeroSet
#print axioms Goldbach.zeroCountL
#print axioms Goldbach.bwZeroSet
#print axioms Goldbach.zeroCountZeta
#print axioms Goldbach.bmorEll
#print axioms Goldbach.D1_BMOR
#print axioms Goldbach.D1_used
#print axioms Goldbach.D1_BMOR_imp_D1_used
#print axioms Goldbach.D2_BW
#print axioms Goldbach.BinaryGoldbachUpTo
-- Goldbach/Basic.lean: 6
#print axioms Goldbach.GRHHyp
#print axioms Goldbach.IsSumOfTwoPrimes
#print axioms Goldbach.isSumOfTwoPrimes_iff_bounded
#print axioms Goldbach.goldbachExceptions
#print axioms Goldbach.E
#print axioms Goldbach.TheoremA_statement
-- Goldbach/TheoremA.lean: 24
#print axioms Goldbach.C_A
#print axioms Goldbach.C_A_v11
#print axioms Goldbach.X0_A
#print axioms Goldbach.TheoremA_final
#print axioms Goldbach.CorollaryC_final
#print axioms Goldbach.theoremA_final_iff
#print axioms Goldbach.E_eq_zero_of_binaryGoldbachUpTo
#print axioms Goldbach.corollaryC_of_theoremA
#print axioms Goldbach.TheoremA_used
#print axioms Goldbach.CorollaryC_used
#print axioms Goldbach.theoremA_used_iff
#print axioms Goldbach.corollaryC_used_of_theoremA_used
#print axioms Goldbach.theoremA_final_of_used
#print axioms Goldbach.corollaryC_final_of_used
#print axioms Goldbach.C_A6sharp_le_C_A
#print axioms Goldbach.C_A6sharp_coarse_le_C_A
#print axioms Goldbach.C_A_sub_A6sharp_coarse
#print axioms Goldbach.C_A_le_C_A_v11
#print axioms Goldbach.C_4d_le_C_A_v11
#print axioms Goldbach.C_v10_le_C_A_v11
#print axioms Goldbach.C_coarse_le_C_A_v11
#print axioms Goldbach.C_A_v11_sub_coarse
#print axioms Goldbach.C_formula_reported_le_C_A_v11
#print axioms Goldbach.C_le_C_A_v11_of_factor_bounds
-- Goldbach/Cert/Close2cBasic.lean: 9
#print axioms Goldbach.Cert.Box.W0
#print axioms Goldbach.Cert.Box.hasDerivAt_W0
#print axioms Goldbach.Cert.Box.deriv_W0
#print axioms Goldbach.Cert.Box.z0_eq_W0
#print axioms Goldbach.Cert.Box.BZ_e_pos
#print axioms Goldbach.Cert.Box.z0_pos
#print axioms Goldbach.Cert.Sharp.a0Val_eq_def
#print axioms Goldbach.Cert.Sharp.a0_le
#print axioms Goldbach.bmorEll_eq_ellD1
-- Goldbach/Elementary/Chebyshev.lean: 28
#print axioms Goldbach.Elementary.Vterm
#print axioms Goldbach.Elementary.V
#print axioms Goldbach.Elementary.Vterm_nonneg
#print axioms Goldbach.Elementary.Vterm_zero
#print axioms Goldbach.Elementary.Vterm_summable
#print axioms Goldbach.Elementary.etaP
#print axioms Goldbach.Elementary.exp3_eq
#print axioms Goldbach.Elementary.exc_lower
#print axioms Goldbach.Elementary.weight_ge
#print axioms Goldbach.Elementary.m_b_pos
#print axioms Goldbach.Elementary.E_split
#print axioms Goldbach.Elementary.cheb_step
#print axioms Goldbach.Elementary.E_le_half
#print axioms Goldbach.Elementary.rpow_five_halves
#print axioms Goldbach.Elementary.block_bound
#print axioms Goldbach.Elementary.blocks_induction
#print axioms Goldbach.Elementary.calK
#print axioms Goldbach.Elementary.P7_c
#print axioms Goldbach.Elementary.P7_d
#print axioms Goldbach.Elementary.PropKstar_analytic
#print axioms Goldbach.Elementary.PropKstar_sharp
#print axioms Goldbach.Elementary.propKstar_of_sharp
#print axioms Goldbach.Elementary.sharp_eta_eq
#print axioms Goldbach.Elementary.C_formula_eq
#print axioms Goldbach.Elementary.theoremA_used_of_propKstar
#print axioms Goldbach.Elementary.corollaryC_used_of_propKstar
#print axioms Goldbach.Elementary.theoremA_of_propKstar
#print axioms Goldbach.Elementary.corollaryC_of_propKstar
-- Goldbach/Analytic/M3bExtra.lean: 1
#print axioms Goldbach.Analytic.summable_Zchi
-- Goldbach/Analytic/Certified.lean: 9
#print axioms Goldbach.Analytic.explicit_formula_certified
#print axioms Goldbach.Analytic.R0_one_eq_certified
#print axioms Goldbach.Analytic.norm_R0_one_le_cert_certified
#print axioms Goldbach.Analytic.norm_R0_one_le_cert_q1_certified
#print axioms Goldbach.Analytic.norm_R0_one_le_Zhat_certified
#print axioms Goldbach.Analytic.norm_R0_one_le_Rcal_certified
#print axioms Goldbach.Analytic.norm_R0_le_Rcal_certified
#print axioms Goldbach.Analytic.norm_R0_one_le_R1_certified
#print axioms Goldbach.Analytic.norm_R0_le_Zhat_certified
-- Goldbach/Analytic/ZetaConj.lean: 2
#print axioms Goldbach.Analytic.zeroMult_one_conj
#print axioms Goldbach.Analytic.achi_one_eq_Zchi
-- Regression / controls
#print axioms Goldbach.Cert.Sharp.C_le_C_A
#print axioms Goldbach.Analytic.L11_statement_holds
#print axioms Goldbach.Cert.Box.n0D1
#print axioms Goldbach.Cert.Box.n0Zeta
#print axioms Goldbach.Analytic.L11Hyp
#print axioms Goldbach.Analytic.L11_statement
