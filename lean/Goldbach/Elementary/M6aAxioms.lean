/-
Faz 5 Lean M6a (results/faz5_M6a/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M6a_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM6a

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
  `Goldbach.Elementary.eFac,
  `Goldbach.Elementary.eFac_ge_one,
  `Goldbach.Elementary.prod_eFac_range,
  `Goldbach.Elementary.eFac_partial_mono,
  `Goldbach.Elementary.eFac_partial_le_range,
  `Goldbach.Elementary.hasProd_eFac,
  `Goldbach.Elementary.tprod_eFac_le,
  `Goldbach.Elementary.le_tprod_eFac,
  `Goldbach.Elementary.primesBelow_prod_le_tprod,
  `Goldbach.Elementary.sum_Ioc_telescope,
  `Goldbach.Elementary.prod_primesBelow_le,
  `Goldbach.Elementary.x8b,
  `Goldbach.Elementary.xhalf,
  `Goldbach.Elementary.xT,
  `Goldbach.Elementary.xg,
  `Goldbach.Elementary.c8b,
  `Goldbach.Elementary.chalf,
  `Goldbach.Elementary.cT,
  `Goldbach.Elementary.cg,
  `Goldbach.Elementary.cast_pred_real,
  `Goldbach.Elementary.x8b_nonneg,
  `Goldbach.Elementary.xhalf_nonneg,
  `Goldbach.Elementary.xT_nonneg,
  `Goldbach.Elementary.xg_nonneg,
  `Goldbach.Elementary.x8b_tele,
  `Goldbach.Elementary.c8b_partial_le,
  `Goldbach.Elementary.xT_tele,
  `Goldbach.Elementary.xg_tele,
  `Goldbach.Elementary.anti_c_div,
  `Goldbach.Elementary.nonneg_c_div,
  `Goldbach.Elementary.cT_partial_le,
  `Goldbach.Elementary.cg_partial_le,
  `Goldbach.Elementary.xhalf_tele,
  `Goldbach.Elementary.chalf_partial_le,
  `Goldbach.Elementary.hasProd_c8b,
  `Goldbach.Elementary.hasProd_chalf,
  `Goldbach.Elementary.hasProd_cT,
  `Goldbach.Elementary.hasProd_cg,
  `Goldbach.Elementary.c8b_le_c8bP,
  `Goldbach.Elementary.chalf_le_chalfP,
  `Goldbach.Elementary.cT_le_cTP,
  `Goldbach.Elementary.cg_le_cgP,
  `Goldbach.Elementary.c8b_le_cert,
  `Goldbach.Elementary.chalf_le_cert,
  `Goldbach.Elementary.cT_le_cert,
  `Goldbach.Elementary.cg_le_cert,
  `Goldbach.Elementary.partial_le_c8b,
  `Goldbach.Elementary.partial_le_chalf,
  `Goldbach.Elementary.partial_le_cT,
  `Goldbach.Elementary.partial_le_cg,
  `Goldbach.Elementary.one_le_c8b,
  `Goldbach.Elementary.one_le_chalf,
  `Goldbach.Elementary.one_le_cT,
  `Goldbach.Elementary.one_le_cg,
  `Goldbach.Elementary.sum_inv_le_one_add_log,
  `Goldbach.Elementary.sum_inv_sq_tail_le,
  `Goldbach.Elementary.sum_inv_Ioc_le,
  `Goldbach.Elementary.sum_range_le_Icc,
  `Goldbach.Elementary.sum_filter_dvd_eq,
  `Goldbach.Elementary.card_filter_dvd_le,
  `Goldbach.Elementary.sum_filter_dvd_inv_le,
  `Goldbach.Elementary.sum_filter_dvd_tail_le,
  `Goldbach.Elementary.sum_filter_dvd_Ioc_le,
  `Goldbach.Elementary.expand_sum_eq,
  `Goldbach.Elementary.expand_sum_le,
  `Goldbach.Elementary.sqf_sum_le,
  `Goldbach.Elementary.one_le_of_mem_primeFactors,
  `Goldbach.Elementary.totient_mul_prod_real,
  `Goldbach.Elementary.q_div_totient_eq,
  `Goldbach.Elementary.totient_eq_prod_of_squarefree,
  `Goldbach.Elementary.A4b_mu_le_inv,
  `Goldbach.Elementary.x8b_eq_div,
  `Goldbach.Elementary.prod_primesBelow_8b,
  `Goldbach.Elementary.inv_pred_nonneg,
  `Goldbach.Elementary.A4b_inv_totient,
  `Goldbach.Elementary.A4b_q_div_totient,
  `Goldbach.Elementary.mu_sq_div_totient_sqrt,
  `Goldbach.Elementary.A4c_partial,
  `Goldbach.Elementary.A4c_term_nonneg,
  `Goldbach.Elementary.A4c_range,
  `Goldbach.Elementary.A4c_summable,
  `Goldbach.Elementary.A4c_tsum,
  `Goldbach.Elementary.hT,
  `Goldbach.Elementary.hT_nonneg,
  `Goldbach.Elementary.hT_div,
  `Goldbach.Elementary.prod_primesBelow_T,
  `Goldbach.Elementary.q_div_totient_sq,
  `Goldbach.Elementary.mu_sq_le_one,
  `Goldbach.Elementary.A4d_tail,
  `Goldbach.Elementary.A4d_tail_tsum,
  `Goldbach.Elementary.A4d_sq,
  `Goldbach.Elementary.A4d_log,
  `Goldbach.Elementary.A4b_inv_totient_cert,
  `Goldbach.Elementary.A4b_q_div_totient_cert,
  `Goldbach.Elementary.A4c_tsum_cert,
  `Goldbach.Elementary.A4d_tail_cert,
  `Goldbach.Elementary.A4d_sq_cert,
  `Goldbach.Elementary.A4d_log_cert,
  `Goldbach.Elementary.rho,
  `Goldbach.Elementary.kRho,
  `Goldbach.Elementary.rho_sq,
  `Goldbach.Elementary.kRho_nonneg,
  `Goldbach.Elementary.kRho_eq,
  `Goldbach.Elementary.split_sum_le,
  `Goldbach.Elementary.one_le_prod_primes,
  `Goldbach.Elementary.sum_inv_prod_le,
  `Goldbach.Elementary.Sj_le,
  `Goldbach.Elementary.A5_1,
  `Goldbach.Elementary.A5_1_cert]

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
  `Goldbach.Elementary.eFac,
  `Goldbach.Elementary.eFac_ge_one,
  `Goldbach.Elementary.prod_eFac_range,
  `Goldbach.Elementary.eFac_partial_mono,
  `Goldbach.Elementary.eFac_partial_le_range,
  `Goldbach.Elementary.hasProd_eFac,
  `Goldbach.Elementary.tprod_eFac_le,
  `Goldbach.Elementary.le_tprod_eFac,
  `Goldbach.Elementary.primesBelow_prod_le_tprod,
  `Goldbach.Elementary.sum_Ioc_telescope,
  `Goldbach.Elementary.prod_primesBelow_le,
  `Goldbach.Elementary.x8b,
  `Goldbach.Elementary.xhalf,
  `Goldbach.Elementary.xT,
  `Goldbach.Elementary.xg,
  `Goldbach.Elementary.c8b,
  `Goldbach.Elementary.chalf,
  `Goldbach.Elementary.cT,
  `Goldbach.Elementary.cg,
  `Goldbach.Elementary.cast_pred_real,
  `Goldbach.Elementary.x8b_nonneg,
  `Goldbach.Elementary.xhalf_nonneg,
  `Goldbach.Elementary.xT_nonneg,
  `Goldbach.Elementary.xg_nonneg,
  `Goldbach.Elementary.x8b_tele,
  `Goldbach.Elementary.c8b_partial_le,
  `Goldbach.Elementary.xT_tele,
  `Goldbach.Elementary.xg_tele,
  `Goldbach.Elementary.anti_c_div,
  `Goldbach.Elementary.nonneg_c_div,
  `Goldbach.Elementary.cT_partial_le,
  `Goldbach.Elementary.cg_partial_le,
  `Goldbach.Elementary.xhalf_tele,
  `Goldbach.Elementary.chalf_partial_le,
  `Goldbach.Elementary.hasProd_c8b,
  `Goldbach.Elementary.hasProd_chalf,
  `Goldbach.Elementary.hasProd_cT,
  `Goldbach.Elementary.hasProd_cg,
  `Goldbach.Elementary.c8b_le_c8bP,
  `Goldbach.Elementary.chalf_le_chalfP,
  `Goldbach.Elementary.cT_le_cTP,
  `Goldbach.Elementary.cg_le_cgP,
  `Goldbach.Elementary.c8b_le_cert,
  `Goldbach.Elementary.chalf_le_cert,
  `Goldbach.Elementary.cT_le_cert,
  `Goldbach.Elementary.cg_le_cert,
  `Goldbach.Elementary.partial_le_c8b,
  `Goldbach.Elementary.partial_le_chalf,
  `Goldbach.Elementary.partial_le_cT,
  `Goldbach.Elementary.partial_le_cg,
  `Goldbach.Elementary.one_le_c8b,
  `Goldbach.Elementary.one_le_chalf,
  `Goldbach.Elementary.one_le_cT,
  `Goldbach.Elementary.one_le_cg,
  `Goldbach.Elementary.sum_inv_le_one_add_log,
  `Goldbach.Elementary.sum_inv_sq_tail_le,
  `Goldbach.Elementary.sum_inv_Ioc_le,
  `Goldbach.Elementary.sum_range_le_Icc,
  `Goldbach.Elementary.sum_filter_dvd_eq,
  `Goldbach.Elementary.card_filter_dvd_le,
  `Goldbach.Elementary.sum_filter_dvd_inv_le,
  `Goldbach.Elementary.sum_filter_dvd_tail_le,
  `Goldbach.Elementary.sum_filter_dvd_Ioc_le,
  `Goldbach.Elementary.expand_sum_eq,
  `Goldbach.Elementary.expand_sum_le,
  `Goldbach.Elementary.sqf_sum_le,
  `Goldbach.Elementary.one_le_of_mem_primeFactors,
  `Goldbach.Elementary.totient_mul_prod_real,
  `Goldbach.Elementary.q_div_totient_eq,
  `Goldbach.Elementary.totient_eq_prod_of_squarefree,
  `Goldbach.Elementary.A4b_mu_le_inv,
  `Goldbach.Elementary.x8b_eq_div,
  `Goldbach.Elementary.prod_primesBelow_8b,
  `Goldbach.Elementary.inv_pred_nonneg,
  `Goldbach.Elementary.A4b_inv_totient,
  `Goldbach.Elementary.A4b_q_div_totient,
  `Goldbach.Elementary.mu_sq_div_totient_sqrt,
  `Goldbach.Elementary.A4c_partial,
  `Goldbach.Elementary.A4c_term_nonneg,
  `Goldbach.Elementary.A4c_range,
  `Goldbach.Elementary.A4c_summable,
  `Goldbach.Elementary.A4c_tsum,
  `Goldbach.Elementary.hT,
  `Goldbach.Elementary.hT_nonneg,
  `Goldbach.Elementary.hT_div,
  `Goldbach.Elementary.prod_primesBelow_T,
  `Goldbach.Elementary.q_div_totient_sq,
  `Goldbach.Elementary.mu_sq_le_one,
  `Goldbach.Elementary.A4d_tail,
  `Goldbach.Elementary.A4d_tail_tsum,
  `Goldbach.Elementary.A4d_sq,
  `Goldbach.Elementary.A4d_log,
  `Goldbach.Elementary.A4b_inv_totient_cert,
  `Goldbach.Elementary.A4b_q_div_totient_cert,
  `Goldbach.Elementary.A4c_tsum_cert,
  `Goldbach.Elementary.A4d_tail_cert,
  `Goldbach.Elementary.A4d_sq_cert,
  `Goldbach.Elementary.A4d_log_cert,
  `Goldbach.Elementary.rho,
  `Goldbach.Elementary.kRho,
  `Goldbach.Elementary.rho_sq,
  `Goldbach.Elementary.kRho_nonneg,
  `Goldbach.Elementary.kRho_eq,
  `Goldbach.Elementary.split_sum_le,
  `Goldbach.Elementary.one_le_prod_primes,
  `Goldbach.Elementary.sum_inv_prod_le,
  `Goldbach.Elementary.Sj_le,
  `Goldbach.Elementary.A5_1,
  `Goldbach.Elementary.A5_1_cert]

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

end Goldbach.CheckM6a

-- Goldbach/Elementary/EulerMajorants.lean: 54
#print axioms Goldbach.Elementary.eFac
#print axioms Goldbach.Elementary.eFac_ge_one
#print axioms Goldbach.Elementary.prod_eFac_range
#print axioms Goldbach.Elementary.eFac_partial_mono
#print axioms Goldbach.Elementary.eFac_partial_le_range
#print axioms Goldbach.Elementary.hasProd_eFac
#print axioms Goldbach.Elementary.tprod_eFac_le
#print axioms Goldbach.Elementary.le_tprod_eFac
#print axioms Goldbach.Elementary.primesBelow_prod_le_tprod
#print axioms Goldbach.Elementary.sum_Ioc_telescope
#print axioms Goldbach.Elementary.prod_primesBelow_le
#print axioms Goldbach.Elementary.x8b
#print axioms Goldbach.Elementary.xhalf
#print axioms Goldbach.Elementary.xT
#print axioms Goldbach.Elementary.xg
#print axioms Goldbach.Elementary.c8b
#print axioms Goldbach.Elementary.chalf
#print axioms Goldbach.Elementary.cT
#print axioms Goldbach.Elementary.cg
#print axioms Goldbach.Elementary.cast_pred_real
#print axioms Goldbach.Elementary.x8b_nonneg
#print axioms Goldbach.Elementary.xhalf_nonneg
#print axioms Goldbach.Elementary.xT_nonneg
#print axioms Goldbach.Elementary.xg_nonneg
#print axioms Goldbach.Elementary.x8b_tele
#print axioms Goldbach.Elementary.c8b_partial_le
#print axioms Goldbach.Elementary.xT_tele
#print axioms Goldbach.Elementary.xg_tele
#print axioms Goldbach.Elementary.anti_c_div
#print axioms Goldbach.Elementary.nonneg_c_div
#print axioms Goldbach.Elementary.cT_partial_le
#print axioms Goldbach.Elementary.cg_partial_le
#print axioms Goldbach.Elementary.xhalf_tele
#print axioms Goldbach.Elementary.chalf_partial_le
#print axioms Goldbach.Elementary.hasProd_c8b
#print axioms Goldbach.Elementary.hasProd_chalf
#print axioms Goldbach.Elementary.hasProd_cT
#print axioms Goldbach.Elementary.hasProd_cg
#print axioms Goldbach.Elementary.c8b_le_c8bP
#print axioms Goldbach.Elementary.chalf_le_chalfP
#print axioms Goldbach.Elementary.cT_le_cTP
#print axioms Goldbach.Elementary.cg_le_cgP
#print axioms Goldbach.Elementary.c8b_le_cert
#print axioms Goldbach.Elementary.chalf_le_cert
#print axioms Goldbach.Elementary.cT_le_cert
#print axioms Goldbach.Elementary.cg_le_cert
#print axioms Goldbach.Elementary.partial_le_c8b
#print axioms Goldbach.Elementary.partial_le_chalf
#print axioms Goldbach.Elementary.partial_le_cT
#print axioms Goldbach.Elementary.partial_le_cg
#print axioms Goldbach.Elementary.one_le_c8b
#print axioms Goldbach.Elementary.one_le_chalf
#print axioms Goldbach.Elementary.one_le_cT
#print axioms Goldbach.Elementary.one_le_cg
-- Goldbach/Elementary/ArithSums.lean: 44
#print axioms Goldbach.Elementary.sum_inv_le_one_add_log
#print axioms Goldbach.Elementary.sum_inv_sq_tail_le
#print axioms Goldbach.Elementary.sum_inv_Ioc_le
#print axioms Goldbach.Elementary.sum_range_le_Icc
#print axioms Goldbach.Elementary.sum_filter_dvd_eq
#print axioms Goldbach.Elementary.card_filter_dvd_le
#print axioms Goldbach.Elementary.sum_filter_dvd_inv_le
#print axioms Goldbach.Elementary.sum_filter_dvd_tail_le
#print axioms Goldbach.Elementary.sum_filter_dvd_Ioc_le
#print axioms Goldbach.Elementary.expand_sum_eq
#print axioms Goldbach.Elementary.expand_sum_le
#print axioms Goldbach.Elementary.sqf_sum_le
#print axioms Goldbach.Elementary.one_le_of_mem_primeFactors
#print axioms Goldbach.Elementary.totient_mul_prod_real
#print axioms Goldbach.Elementary.q_div_totient_eq
#print axioms Goldbach.Elementary.totient_eq_prod_of_squarefree
#print axioms Goldbach.Elementary.A4b_mu_le_inv
#print axioms Goldbach.Elementary.x8b_eq_div
#print axioms Goldbach.Elementary.prod_primesBelow_8b
#print axioms Goldbach.Elementary.inv_pred_nonneg
#print axioms Goldbach.Elementary.A4b_inv_totient
#print axioms Goldbach.Elementary.A4b_q_div_totient
#print axioms Goldbach.Elementary.mu_sq_div_totient_sqrt
#print axioms Goldbach.Elementary.A4c_partial
#print axioms Goldbach.Elementary.A4c_term_nonneg
#print axioms Goldbach.Elementary.A4c_range
#print axioms Goldbach.Elementary.A4c_summable
#print axioms Goldbach.Elementary.A4c_tsum
#print axioms Goldbach.Elementary.hT
#print axioms Goldbach.Elementary.hT_nonneg
#print axioms Goldbach.Elementary.hT_div
#print axioms Goldbach.Elementary.prod_primesBelow_T
#print axioms Goldbach.Elementary.q_div_totient_sq
#print axioms Goldbach.Elementary.mu_sq_le_one
#print axioms Goldbach.Elementary.A4d_tail
#print axioms Goldbach.Elementary.A4d_tail_tsum
#print axioms Goldbach.Elementary.A4d_sq
#print axioms Goldbach.Elementary.A4d_log
#print axioms Goldbach.Elementary.A4b_inv_totient_cert
#print axioms Goldbach.Elementary.A4b_q_div_totient_cert
#print axioms Goldbach.Elementary.A4c_tsum_cert
#print axioms Goldbach.Elementary.A4d_tail_cert
#print axioms Goldbach.Elementary.A4d_sq_cert
#print axioms Goldbach.Elementary.A4d_log_cert
-- Goldbach/Elementary/RhoMoments.lean: 11
#print axioms Goldbach.Elementary.rho
#print axioms Goldbach.Elementary.kRho
#print axioms Goldbach.Elementary.rho_sq
#print axioms Goldbach.Elementary.kRho_nonneg
#print axioms Goldbach.Elementary.kRho_eq
#print axioms Goldbach.Elementary.split_sum_le
#print axioms Goldbach.Elementary.one_le_prod_primes
#print axioms Goldbach.Elementary.sum_inv_prod_le
#print axioms Goldbach.Elementary.Sj_le
#print axioms Goldbach.Elementary.A5_1
#print axioms Goldbach.Elementary.A5_1_cert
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
