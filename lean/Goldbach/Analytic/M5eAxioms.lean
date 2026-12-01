/-
Faz 5 Lean M5e (results/faz5_M5e/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M5e_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM5e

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
  `Goldbach.Analytic.LowOrder.factZeroLtOneReal,
  `Goldbach.Analytic.LowOrder.cexp_eq_eAdd,
  `Goldbach.Analytic.LowOrder.cexp_nat_eq_eAdd,
  `Goldbach.Analytic.LowOrder.fGen_eq_tsum_eAdd,
  `Goldbach.Analytic.LowOrder.fourier_coe_eq_eAdd,
  `Goldbach.Analytic.LowOrder.eM_eq_eAdd,
  `Goldbach.Analytic.LowOrder.norm_eAdd,
  `Goldbach.Analytic.LowOrder.eAdd_add,
  `Goldbach.Analytic.LowOrder.continuous_eAdd,
  `Goldbach.Analytic.LowOrder.continuous_fGen,
  `Goldbach.Analytic.LowOrder.measurable_fGen,
  `Goldbach.Analytic.LowOrder.norm_fGen_le,
  `Goldbach.Analytic.LowOrder.measurable_Efun,
  `Goldbach.Analytic.LowOrder.norm_Efun_le,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_of_bound,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_Efun,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_normSq_Efun,
  `Goldbach.Analytic.LowOrder.memLp_Efun,
  `Goldbach.Analytic.LowOrder.EonT_eq_comp,
  `Goldbach.Analytic.LowOrder.measurable_EonT,
  `Goldbach.Analytic.LowOrder.integrable_EonT,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_eq_integral_eAdd,
  `Goldbach.Analytic.LowOrder.integral_eAdd_mul,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_expSeries,
  `Goldbach.Analytic.LowOrder.summable_norm_coef_fGen,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen,
  `Goldbach.Analytic.LowOrder.memLp_fGen,
  `Goldbach.Analytic.LowOrder.hasSum_int_of_nonneg_support,
  `Goldbach.Analytic.LowOrder.hasSum_nat_of_int,
  `Goldbach.Analytic.LowOrder.parseval_fGen,
  `Goldbach.Analytic.LowOrder.Rfun_eq_zero_of_le_three,
  `Goldbach.Analytic.LowOrder.antidiag_coef_eq,
  `Goldbach.Analytic.LowOrder.fGen_sq_eq,
  `Goldbach.Analytic.LowOrder.summable_norm_coef_fGen_sq,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen_sq,
  `Goldbach.Analytic.LowOrder.P1_parseval,
  `Goldbach.Analytic.LowOrder.P1_parseval_Mfun,
  `Goldbach.Analytic.LowOrder.fourierCoeff_EonT,
  `Goldbach.Analytic.LowOrder.parseval_EonT,
  `Goldbach.Analytic.Farey.normSq_Yb,
  `Goldbach.Analytic.Farey.integral_core_normYb_sq,
  `Goldbach.Analytic.Farey.integral_core_normYb_sq_le,
  `Goldbach.Analytic.Farey.norm_Yb_inv_sq,
  `Goldbach.Analytic.Farey.integrable_normYb_inv_sq,
  `Goldbach.Analytic.Farey.integrable_Yb_sq,
  `Goldbach.Analytic.Farey.hasDerivAt_prim,
  `Goldbach.Analytic.Farey.norm_cexp_neg_mul,
  `Goldbach.Analytic.Farey.integral_t_mul_exp_neg,
  `Goldbach.Analytic.Farey.continuous_gL,
  `Goldbach.Analytic.Farey.gL_eq_zero,
  `Goldbach.Analytic.Farey.gL_eq_pos,
  `Goldbach.Analytic.Farey.integrable_gL,
  `Goldbach.Analytic.Farey.fourier_gL,
  `Goldbach.Analytic.Farey.integrable_fourier_gL,
  `Goldbach.Analytic.Farey.laplace_Yb_sq,
  `Goldbach.Analytic.Farey.den_div_of_coprime,
  `Goldbach.Analytic.Farey.num_div_of_coprime,
  `Goldbach.Analytic.Farey.sum_Fpt,
  `Goldbach.Analytic.Farey.Mfun_core0,
  `Goldbach.Analytic.Farey.Mfun_indep,
  `Goldbach.Analytic.Farey.delta_pos,
  `Goldbach.Analytic.Farey.measurableSet_core,
  `Goldbach.Analytic.Farey.core_add_one,
  `Goldbach.Analytic.Farey.mem_core_iff_local,
  `Goldbach.Analytic.Farey.integral_cores,
  `Goldbach.Analytic.Farey.Mfun_eq_zero_off,
  `Goldbach.Analytic.Farey.intervalIntegrable_comp_add,
  `Goldbach.Analytic.Farey.mem_uIcc_abs,
  `Goldbach.Analytic.Farey.sum_cores_eq,
  `Goldbach.Analytic.Farey.P2_5_cross,
  `Goldbach.Analytic.Farey.P2_5_weight_sq,
  `Goldbach.Analytic.Farey.eAdd_neg_int_add_one,
  `Goldbach.Analytic.Farey.P2_5_coeff_Msq,
  `Goldbach.Analytic.Farey.P2_5_L2]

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
  `Goldbach.Analytic.LowOrder.factZeroLtOneReal,
  `Goldbach.Analytic.LowOrder.cexp_eq_eAdd,
  `Goldbach.Analytic.LowOrder.cexp_nat_eq_eAdd,
  `Goldbach.Analytic.LowOrder.fGen_eq_tsum_eAdd,
  `Goldbach.Analytic.LowOrder.fourier_coe_eq_eAdd,
  `Goldbach.Analytic.LowOrder.eM_eq_eAdd,
  `Goldbach.Analytic.LowOrder.norm_eAdd,
  `Goldbach.Analytic.LowOrder.eAdd_add,
  `Goldbach.Analytic.LowOrder.continuous_eAdd,
  `Goldbach.Analytic.LowOrder.continuous_fGen,
  `Goldbach.Analytic.LowOrder.measurable_fGen,
  `Goldbach.Analytic.LowOrder.norm_fGen_le,
  `Goldbach.Analytic.LowOrder.measurable_Efun,
  `Goldbach.Analytic.LowOrder.norm_Efun_le,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_of_bound,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_Efun,
  `Goldbach.Analytic.LowOrder.intervalIntegrable_normSq_Efun,
  `Goldbach.Analytic.LowOrder.memLp_Efun,
  `Goldbach.Analytic.LowOrder.EonT_eq_comp,
  `Goldbach.Analytic.LowOrder.measurable_EonT,
  `Goldbach.Analytic.LowOrder.integrable_EonT,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_eq_integral_eAdd,
  `Goldbach.Analytic.LowOrder.integral_eAdd_mul,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_expSeries,
  `Goldbach.Analytic.LowOrder.summable_norm_coef_fGen,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen,
  `Goldbach.Analytic.LowOrder.memLp_fGen,
  `Goldbach.Analytic.LowOrder.hasSum_int_of_nonneg_support,
  `Goldbach.Analytic.LowOrder.hasSum_nat_of_int,
  `Goldbach.Analytic.LowOrder.parseval_fGen,
  `Goldbach.Analytic.LowOrder.Rfun_eq_zero_of_le_three,
  `Goldbach.Analytic.LowOrder.antidiag_coef_eq,
  `Goldbach.Analytic.LowOrder.fGen_sq_eq,
  `Goldbach.Analytic.LowOrder.summable_norm_coef_fGen_sq,
  `Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen_sq,
  `Goldbach.Analytic.LowOrder.P1_parseval,
  `Goldbach.Analytic.LowOrder.P1_parseval_Mfun,
  `Goldbach.Analytic.LowOrder.fourierCoeff_EonT,
  `Goldbach.Analytic.LowOrder.parseval_EonT,
  `Goldbach.Analytic.Farey.normSq_Yb,
  `Goldbach.Analytic.Farey.integral_core_normYb_sq,
  `Goldbach.Analytic.Farey.integral_core_normYb_sq_le,
  `Goldbach.Analytic.Farey.norm_Yb_inv_sq,
  `Goldbach.Analytic.Farey.integrable_normYb_inv_sq,
  `Goldbach.Analytic.Farey.integrable_Yb_sq,
  `Goldbach.Analytic.Farey.hasDerivAt_prim,
  `Goldbach.Analytic.Farey.norm_cexp_neg_mul,
  `Goldbach.Analytic.Farey.integral_t_mul_exp_neg,
  `Goldbach.Analytic.Farey.continuous_gL,
  `Goldbach.Analytic.Farey.gL_eq_zero,
  `Goldbach.Analytic.Farey.gL_eq_pos,
  `Goldbach.Analytic.Farey.integrable_gL,
  `Goldbach.Analytic.Farey.fourier_gL,
  `Goldbach.Analytic.Farey.integrable_fourier_gL,
  `Goldbach.Analytic.Farey.laplace_Yb_sq,
  `Goldbach.Analytic.Farey.den_div_of_coprime,
  `Goldbach.Analytic.Farey.num_div_of_coprime,
  `Goldbach.Analytic.Farey.sum_Fpt,
  `Goldbach.Analytic.Farey.Mfun_core0,
  `Goldbach.Analytic.Farey.Mfun_indep,
  `Goldbach.Analytic.Farey.delta_pos,
  `Goldbach.Analytic.Farey.measurableSet_core,
  `Goldbach.Analytic.Farey.core_add_one,
  `Goldbach.Analytic.Farey.mem_core_iff_local,
  `Goldbach.Analytic.Farey.integral_cores,
  `Goldbach.Analytic.Farey.Mfun_eq_zero_off,
  `Goldbach.Analytic.Farey.intervalIntegrable_comp_add,
  `Goldbach.Analytic.Farey.mem_uIcc_abs,
  `Goldbach.Analytic.Farey.sum_cores_eq,
  `Goldbach.Analytic.Farey.P2_5_cross,
  `Goldbach.Analytic.Farey.P2_5_weight_sq,
  `Goldbach.Analytic.Farey.eAdd_neg_int_add_one,
  `Goldbach.Analytic.Farey.P2_5_coeff_Msq,
  `Goldbach.Analytic.Farey.P2_5_L2]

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

end Goldbach.CheckM5e

-- Goldbach/Analytic/FourierBridge.lean: 21
#print axioms Goldbach.Analytic.LowOrder.factZeroLtOneReal
#print axioms Goldbach.Analytic.LowOrder.cexp_eq_eAdd
#print axioms Goldbach.Analytic.LowOrder.cexp_nat_eq_eAdd
#print axioms Goldbach.Analytic.LowOrder.fGen_eq_tsum_eAdd
#print axioms Goldbach.Analytic.LowOrder.fourier_coe_eq_eAdd
#print axioms Goldbach.Analytic.LowOrder.eM_eq_eAdd
#print axioms Goldbach.Analytic.LowOrder.norm_eAdd
#print axioms Goldbach.Analytic.LowOrder.eAdd_add
#print axioms Goldbach.Analytic.LowOrder.continuous_eAdd
#print axioms Goldbach.Analytic.LowOrder.continuous_fGen
#print axioms Goldbach.Analytic.LowOrder.measurable_fGen
#print axioms Goldbach.Analytic.LowOrder.norm_fGen_le
#print axioms Goldbach.Analytic.LowOrder.measurable_Efun
#print axioms Goldbach.Analytic.LowOrder.norm_Efun_le
#print axioms Goldbach.Analytic.LowOrder.intervalIntegrable_of_bound
#print axioms Goldbach.Analytic.LowOrder.intervalIntegrable_Efun
#print axioms Goldbach.Analytic.LowOrder.intervalIntegrable_normSq_Efun
#print axioms Goldbach.Analytic.LowOrder.memLp_Efun
#print axioms Goldbach.Analytic.LowOrder.EonT_eq_comp
#print axioms Goldbach.Analytic.LowOrder.measurable_EonT
#print axioms Goldbach.Analytic.LowOrder.integrable_EonT
-- Goldbach/Analytic/ParsevalP1.lean: 18
#print axioms Goldbach.Analytic.LowOrder.fourierCoeffOn_eq_integral_eAdd
#print axioms Goldbach.Analytic.LowOrder.integral_eAdd_mul
#print axioms Goldbach.Analytic.LowOrder.fourierCoeffOn_expSeries
#print axioms Goldbach.Analytic.LowOrder.summable_norm_coef_fGen
#print axioms Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen
#print axioms Goldbach.Analytic.LowOrder.memLp_fGen
#print axioms Goldbach.Analytic.LowOrder.hasSum_int_of_nonneg_support
#print axioms Goldbach.Analytic.LowOrder.hasSum_nat_of_int
#print axioms Goldbach.Analytic.LowOrder.parseval_fGen
#print axioms Goldbach.Analytic.LowOrder.Rfun_eq_zero_of_le_three
#print axioms Goldbach.Analytic.LowOrder.antidiag_coef_eq
#print axioms Goldbach.Analytic.LowOrder.fGen_sq_eq
#print axioms Goldbach.Analytic.LowOrder.summable_norm_coef_fGen_sq
#print axioms Goldbach.Analytic.LowOrder.fourierCoeffOn_fGen_sq
#print axioms Goldbach.Analytic.LowOrder.P1_parseval
#print axioms Goldbach.Analytic.LowOrder.P1_parseval_Mfun
#print axioms Goldbach.Analytic.LowOrder.fourierCoeff_EonT
#print axioms Goldbach.Analytic.LowOrder.parseval_EonT
-- Goldbach/Analytic/Laplace.lean: 16
#print axioms Goldbach.Analytic.Farey.normSq_Yb
#print axioms Goldbach.Analytic.Farey.integral_core_normYb_sq
#print axioms Goldbach.Analytic.Farey.integral_core_normYb_sq_le
#print axioms Goldbach.Analytic.Farey.norm_Yb_inv_sq
#print axioms Goldbach.Analytic.Farey.integrable_normYb_inv_sq
#print axioms Goldbach.Analytic.Farey.integrable_Yb_sq
#print axioms Goldbach.Analytic.Farey.hasDerivAt_prim
#print axioms Goldbach.Analytic.Farey.norm_cexp_neg_mul
#print axioms Goldbach.Analytic.Farey.integral_t_mul_exp_neg
#print axioms Goldbach.Analytic.Farey.continuous_gL
#print axioms Goldbach.Analytic.Farey.gL_eq_zero
#print axioms Goldbach.Analytic.Farey.gL_eq_pos
#print axioms Goldbach.Analytic.Farey.integrable_gL
#print axioms Goldbach.Analytic.Farey.fourier_gL
#print axioms Goldbach.Analytic.Farey.integrable_fourier_gL
#print axioms Goldbach.Analytic.Farey.laplace_Yb_sq
-- Goldbach/Analytic/CoreIntegrals.lean: 19
#print axioms Goldbach.Analytic.Farey.den_div_of_coprime
#print axioms Goldbach.Analytic.Farey.num_div_of_coprime
#print axioms Goldbach.Analytic.Farey.sum_Fpt
#print axioms Goldbach.Analytic.Farey.Mfun_core0
#print axioms Goldbach.Analytic.Farey.Mfun_indep
#print axioms Goldbach.Analytic.Farey.delta_pos
#print axioms Goldbach.Analytic.Farey.measurableSet_core
#print axioms Goldbach.Analytic.Farey.core_add_one
#print axioms Goldbach.Analytic.Farey.mem_core_iff_local
#print axioms Goldbach.Analytic.Farey.integral_cores
#print axioms Goldbach.Analytic.Farey.Mfun_eq_zero_off
#print axioms Goldbach.Analytic.Farey.intervalIntegrable_comp_add
#print axioms Goldbach.Analytic.Farey.mem_uIcc_abs
#print axioms Goldbach.Analytic.Farey.sum_cores_eq
#print axioms Goldbach.Analytic.Farey.P2_5_cross
#print axioms Goldbach.Analytic.Farey.P2_5_weight_sq
#print axioms Goldbach.Analytic.Farey.eAdd_neg_int_add_one
#print axioms Goldbach.Analytic.Farey.P2_5_coeff_Msq
#print axioms Goldbach.Analytic.Farey.P2_5_L2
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
