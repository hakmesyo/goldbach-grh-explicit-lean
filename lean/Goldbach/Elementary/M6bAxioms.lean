/-
Faz 5 Lean M6a (results/faz5_M6b/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M6b_axioms_gen.py). Generated; do not edit by hand.
-/
import Goldbach.Elementary.Chebyshev
import Goldbach.Analytic.M3bExtra
import Goldbach.Analytic.LeftEdgeExtra
import Goldbach.Analytic.L11
import Goldbach.Analytic.Certified
import Goldbach.Analytic.ZetaConj
import Goldbach.Analytic.ZeroMajorantsA6
import Goldbach.Analytic.CurveSegment
import Goldbach.Analytic.LemmaUAnalytic
import Goldbach.Analytic.A8Jsharp
import Goldbach.Analytic.LemmaA9
import Goldbach.Analytic.LowOrder
import Goldbach.Analytic.GaussSums
import Goldbach.Analytic.ZeroSumsConj
import Goldbach.Analytic.ThetaBound
import Goldbach.Analytic.Farey
import Goldbach.Analytic.MajorArcs
import Goldbach.Analytic.ArcBound
import Goldbach.Analytic.GaussOrth
import Goldbach.Analytic.FourierBridge
import Goldbach.Analytic.ParsevalP1
import Goldbach.Analytic.Laplace
import Goldbach.Analytic.CoreIntegrals
import Goldbach.Elementary.EulerMajorants
import Goldbach.Elementary.ArithSums
import Goldbach.Elementary.RhoMoments
import Goldbach.Analytic.CoreIntegralsA3
import Goldbach.Elementary.RamanujanSums
import Goldbach.Elementary.MuPhiLower
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM6b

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
  `Goldbach.Analytic.achi_one_eq_Zchi,
  `Goldbach.Analytic.Farey.norm_Yb_rpow_neg,
  `Goldbach.Analytic.Farey.lemmaA3,
  `Goldbach.Analytic.Farey.integral_core_normYb_inv,
  `Goldbach.Elementary.cq,
  `Goldbach.Elementary.cqZ,
  `Goldbach.Elementary.eAdd_eq_eM,
  `Goldbach.Elementary.eM_pow,
  `Goldbach.Elementary.sum_range_eM_mul,
  `Goldbach.Elementary.sum_range_filter_dvd,
  `Goldbach.Elementary.cq_kluyver,
  `Goldbach.Elementary.hDiv,
  `Goldbach.Elementary.hDiv_apply,
  `Goldbach.Elementary.isMultiplicative_hDiv,
  `Goldbach.Elementary.cqZ_eq_mul,
  `Goldbach.Elementary.isMultiplicative_cqZ,
  `Goldbach.Elementary.cqZ_mul,
  `Goldbach.Elementary.cqZ_prime,
  `Goldbach.Elementary.cqZ_sqf,
  `Goldbach.Elementary.gam,
  `Goldbach.Elementary.gP5,
  `Goldbach.Elementary.gP5_eq,
  `Goldbach.Elementary.abs_gP5_eq,
  `Goldbach.Elementary.abs_gam_le,
  `Goldbach.Elementary.prod_abs_gam_le,
  `Goldbach.Elementary.abs_gP5_partial_le,
  `Goldbach.Elementary.gP5_zero,
  `Goldbach.Elementary.P5a_summable,
  `Goldbach.Elementary.eulerFactorS_eq,
  `Goldbach.Elementary.prod_eulerFactorS_eq_sum,
  `Goldbach.Elementary.P5a,
  `Goldbach.Elementary.eAdd_neg,
  `Goldbach.Elementary.sum_eAdd_neg_eq_cqZ,
  `Goldbach.Elementary.smooth_sum_le,
  `Goldbach.Elementary.fiber_sum_le,
  `Goldbach.Elementary.squarefree_prod_primes,
  `Goldbach.Elementary.sum_inv_le_mu_sq,
  `Goldbach.Elementary.rad_le_self,
  `Goldbach.Elementary.L8a,
  `Goldbach.Elementary.sum_two_pow_ge,
  `Goldbach.Elementary.oddK,
  `Goldbach.Elementary.card_oddK_ge,
  `Goldbach.Elementary.extraSet,
  `Goldbach.Elementary.two_pow_mul_odd_inj,
  `Goldbach.Elementary.sum_extraSet,
  `Goldbach.Elementary.extraSet_props,
  `Goldbach.Elementary.A4a,
  `Goldbach.Elementary.A4a_log]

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
  `Goldbach.Analytic.norm_R0_le_Zhat_certified,
  `Goldbach.Elementary.theoremA_of_propKstar,
  `Goldbach.Analytic.Farey.norm_Yb_rpow_neg,
  `Goldbach.Analytic.Farey.lemmaA3,
  `Goldbach.Analytic.Farey.integral_core_normYb_inv,
  `Goldbach.Elementary.cq,
  `Goldbach.Elementary.cqZ,
  `Goldbach.Elementary.eAdd_eq_eM,
  `Goldbach.Elementary.eM_pow,
  `Goldbach.Elementary.sum_range_eM_mul,
  `Goldbach.Elementary.sum_range_filter_dvd,
  `Goldbach.Elementary.cq_kluyver,
  `Goldbach.Elementary.hDiv,
  `Goldbach.Elementary.hDiv_apply,
  `Goldbach.Elementary.isMultiplicative_hDiv,
  `Goldbach.Elementary.cqZ_eq_mul,
  `Goldbach.Elementary.isMultiplicative_cqZ,
  `Goldbach.Elementary.cqZ_mul,
  `Goldbach.Elementary.cqZ_prime,
  `Goldbach.Elementary.cqZ_sqf,
  `Goldbach.Elementary.gam,
  `Goldbach.Elementary.gP5,
  `Goldbach.Elementary.gP5_eq,
  `Goldbach.Elementary.abs_gP5_eq,
  `Goldbach.Elementary.abs_gam_le,
  `Goldbach.Elementary.prod_abs_gam_le,
  `Goldbach.Elementary.abs_gP5_partial_le,
  `Goldbach.Elementary.gP5_zero,
  `Goldbach.Elementary.P5a_summable,
  `Goldbach.Elementary.eulerFactorS_eq,
  `Goldbach.Elementary.prod_eulerFactorS_eq_sum,
  `Goldbach.Elementary.P5a,
  `Goldbach.Elementary.eAdd_neg,
  `Goldbach.Elementary.sum_eAdd_neg_eq_cqZ,
  `Goldbach.Elementary.smooth_sum_le,
  `Goldbach.Elementary.fiber_sum_le,
  `Goldbach.Elementary.squarefree_prod_primes,
  `Goldbach.Elementary.sum_inv_le_mu_sq,
  `Goldbach.Elementary.rad_le_self,
  `Goldbach.Elementary.L8a,
  `Goldbach.Elementary.sum_two_pow_ge,
  `Goldbach.Elementary.oddK,
  `Goldbach.Elementary.card_oddK_ge,
  `Goldbach.Elementary.extraSet,
  `Goldbach.Elementary.two_pow_mul_odd_inj,
  `Goldbach.Elementary.sum_extraSet,
  `Goldbach.Elementary.extraSet_props,
  `Goldbach.Elementary.A4a,
  `Goldbach.Elementary.A4a_log]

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
  match env.find? `Goldbach.CorollaryC_final, env.find? `Goldbach.TheoremA_used with
  | some (.defnInfo a), some (.defnInfo b) =>
    logInfo m!"STMTEQ_NEG Goldbach.TheoremA_used~Goldbach.CorollaryC_final ok={swapD1 a.value == b.value && a.type == b.type}"
  | _, _ => logInfo m!"STMTEQ_NEG Goldbach.TheoremA_used~Goldbach.CorollaryC_final ok=missing"
  match env.find? `Goldbach.D1_BMOR_imp_D1_used with
  | some ci => logInfo m!"BRIDGE_TYPE ok={isBridgeType ci.type}"
  | none => logInfo m!"BRIDGE_TYPE ok=false"
  match env.find? `Goldbach.Cert.Sharp.C_le_C_A with
  | some ci => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n={(binderTypes ci.type).length}"
  | none => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n=missing"

end Goldbach.CheckM6b

-- Goldbach/Analytic/CoreIntegralsA3.lean: 3
#print axioms Goldbach.Analytic.Farey.norm_Yb_rpow_neg
#print axioms Goldbach.Analytic.Farey.lemmaA3
#print axioms Goldbach.Analytic.Farey.integral_core_normYb_inv
-- Goldbach/Elementary/RamanujanSums.lean: 29
#print axioms Goldbach.Elementary.cq
#print axioms Goldbach.Elementary.cqZ
#print axioms Goldbach.Elementary.eAdd_eq_eM
#print axioms Goldbach.Elementary.eM_pow
#print axioms Goldbach.Elementary.sum_range_eM_mul
#print axioms Goldbach.Elementary.sum_range_filter_dvd
#print axioms Goldbach.Elementary.cq_kluyver
#print axioms Goldbach.Elementary.hDiv
#print axioms Goldbach.Elementary.hDiv_apply
#print axioms Goldbach.Elementary.isMultiplicative_hDiv
#print axioms Goldbach.Elementary.cqZ_eq_mul
#print axioms Goldbach.Elementary.isMultiplicative_cqZ
#print axioms Goldbach.Elementary.cqZ_mul
#print axioms Goldbach.Elementary.cqZ_prime
#print axioms Goldbach.Elementary.cqZ_sqf
#print axioms Goldbach.Elementary.gam
#print axioms Goldbach.Elementary.gP5
#print axioms Goldbach.Elementary.gP5_eq
#print axioms Goldbach.Elementary.abs_gP5_eq
#print axioms Goldbach.Elementary.abs_gam_le
#print axioms Goldbach.Elementary.prod_abs_gam_le
#print axioms Goldbach.Elementary.abs_gP5_partial_le
#print axioms Goldbach.Elementary.gP5_zero
#print axioms Goldbach.Elementary.P5a_summable
#print axioms Goldbach.Elementary.eulerFactorS_eq
#print axioms Goldbach.Elementary.prod_eulerFactorS_eq_sum
#print axioms Goldbach.Elementary.P5a
#print axioms Goldbach.Elementary.eAdd_neg
#print axioms Goldbach.Elementary.sum_eAdd_neg_eq_cqZ
-- Goldbach/Elementary/MuPhiLower.lean: 15
#print axioms Goldbach.Elementary.smooth_sum_le
#print axioms Goldbach.Elementary.fiber_sum_le
#print axioms Goldbach.Elementary.squarefree_prod_primes
#print axioms Goldbach.Elementary.sum_inv_le_mu_sq
#print axioms Goldbach.Elementary.rad_le_self
#print axioms Goldbach.Elementary.L8a
#print axioms Goldbach.Elementary.sum_two_pow_ge
#print axioms Goldbach.Elementary.oddK
#print axioms Goldbach.Elementary.card_oddK_ge
#print axioms Goldbach.Elementary.extraSet
#print axioms Goldbach.Elementary.two_pow_mul_odd_inj
#print axioms Goldbach.Elementary.sum_extraSet
#print axioms Goldbach.Elementary.extraSet_props
#print axioms Goldbach.Elementary.A4a
#print axioms Goldbach.Elementary.A4a_log
-- Regression / controls
#print axioms Goldbach.TheoremA_used
#print axioms Goldbach.CorollaryC_used
#print axioms Goldbach.Elementary.theoremA_used_of_propKstar
#print axioms Goldbach.Cert.Sharp.C_le_C_A
#print axioms Goldbach.Analytic.L11_statement_holds
#print axioms Goldbach.Cert.Box.n0D1
#print axioms Goldbach.Cert.Box.n0Zeta
#print axioms Goldbach.Analytic.L11Hyp
#print axioms Goldbach.Analytic.L11_statement
