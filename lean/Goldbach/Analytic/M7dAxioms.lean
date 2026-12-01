/-
Faz 5 Lean M7d (results/faz5_M7d/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M7d_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Analytic.CoresA1
import Goldbach.Elementary.RhoMomentsAbel
import Goldbach.Analytic.VarBridges
import Goldbach.Analytic.VarP4c
import Goldbach.Analytic.VarAssembly
import Goldbach.Analytic.VarP4b
import Goldbach.Analytic.VarP4bArith
import Goldbach.Analytic.VarP4bTcal
import Goldbach.Analytic.VarP4b4
import Goldbach.Analytic.VarP4e
import Goldbach.Analytic.VarP4e3
import Goldbach.Analytic.VarP4a2
import Goldbach.Analytic.VarP4a45
import Goldbach.Analytic.VarImaj
import Goldbach.Analytic.VarP4a3
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM7d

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
  `Goldbach.Analytic.LowOrder.l1fun,
  `Goldbach.Analytic.LowOrder.h1fun,
  `Goldbach.Analytic.LowOrder.XZplus,
  `Goldbach.Analytic.LowOrder.Xhplus,
  `Goldbach.Analytic.LowOrder.XThplus,
  `Goldbach.Analytic.LowOrder.norm_fzeta_sub_inv_le,
  `Goldbach.Analytic.LowOrder.Rcal_one_nonneg,
  `Goldbach.Analytic.LowOrder.h1fun_nonneg,
  `Goldbach.Analytic.LowOrder.norm_Fchi0_le_core,
  `Goldbach.Analytic.LowOrder.integral_w34_le,
  `Goldbach.Analytic.LowOrder.inner_integral_XZ_le,
  `Goldbach.Analytic.LowOrder.integrand_le,
  `Goldbach.Analytic.LowOrder.a1z_nonneg,
  `Goldbach.Analytic.LowOrder.l1fun_nonneg,
  `Goldbach.Analytic.LowOrder.two_pi_delta_div_nu,
  `Goldbach.Analytic.LowOrder.term_le,
  `Goldbach.Analytic.LowOrder.P4a2,
  `Goldbach.Analytic.LowOrder.xA,
  `Goldbach.Analytic.LowOrder.Fplus,
  `Goldbach.Analytic.LowOrder.epsA1,
  `Goldbach.Analytic.LowOrder.A1bound,
  `Goldbach.Analytic.LowOrder.i0fun,
  `Goldbach.Analytic.LowOrder.epsI,
  `Goldbach.Analytic.LowOrder.arctan_ge_pi_div_two_sub_inv,
  `Goldbach.Analytic.LowOrder.P4a4,
  `Goldbach.Analytic.LowOrder.logQ_ge_and_Qsq_le,
  `Goldbach.Analytic.LowOrder.P4a5_of_A1bound,
  `Goldbach.Analytic.LowOrder.epsA1_eq_eA1N,
  `Goldbach.Analytic.LowOrder.mul4_le,
  `Goldbach.Analytic.LowOrder.Rcal_one_eq_R1,
  `Goldbach.Analytic.LowOrder.sharp_facts,
  `Goldbach.Analytic.LowOrder.h1fun_le_h1shN,
  `Goldbach.Analytic.LowOrder.ThetaQ_le_fTh,
  `Goldbach.Analytic.LowOrder.XZplus_le_XZN,
  `Goldbach.Analytic.LowOrder.Xhplus_le_XhN,
  `Goldbach.Analytic.LowOrder.XThplus_le_XTN,
  `Goldbach.Analytic.LowOrder.epsI_le_eIN,
  `Goldbach.Analytic.LowOrder.i0fun_le_i0,
  `Goldbach.Analytic.LowOrder.Imaj_of_A1bound,
  `Goldbach.Analytic.LowOrder.E1i,
  `Goldbach.Analytic.LowOrder.integrableOn_exp_neg,
  `Goldbach.Analytic.LowOrder.integrableOn_exp_neg_div,
  `Goldbach.Analytic.LowOrder.E1i_nonneg,
  `Goldbach.Analytic.LowOrder.integrableOn_log_mul_exp,
  `Goldbach.Analytic.LowOrder.hasDerivAt_neg_exp_neg,
  `Goldbach.Analytic.LowOrder.E1i_add_log_add_euler_le,
  `Goldbach.Analytic.LowOrder.integrableOn_inv_mul_add,
  `Goldbach.Analytic.LowOrder.integral_inv_mul_add,
  `Goldbach.Analytic.LowOrder.main_integral_le,
  `Goldbach.Analytic.LowOrder.E1i_le,
  `Goldbach.Analytic.LowOrder.integral_exp_mul_div,
  `Goldbach.Analytic.LowOrder.log_le_frullani,
  `Goldbach.Analytic.LowOrder.Fr,
  `Goldbach.Analytic.LowOrder.summable_Lam_exp,
  `Goldbach.Analytic.LowOrder.summable_Lam_n_exp,
  `Goldbach.Analytic.LowOrder.Fr_nonneg,
  `Goldbach.Analytic.LowOrder.Fr_shift_le,
  `Goldbach.Analytic.LowOrder.Fr_sub_inv_le,
  `Goldbach.Analytic.LowOrder.P4a3,
  `Goldbach.Analytic.LowOrder.A1bound_holds,
  `Goldbach.Analytic.LowOrder.P4a5,
  `Goldbach.Analytic.LowOrder.Imaj_holds]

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
  `Goldbach.Analytic.LowOrder.l1fun,
  `Goldbach.Analytic.LowOrder.h1fun,
  `Goldbach.Analytic.LowOrder.XZplus,
  `Goldbach.Analytic.LowOrder.Xhplus,
  `Goldbach.Analytic.LowOrder.XThplus,
  `Goldbach.Analytic.LowOrder.norm_fzeta_sub_inv_le,
  `Goldbach.Analytic.LowOrder.Rcal_one_nonneg,
  `Goldbach.Analytic.LowOrder.h1fun_nonneg,
  `Goldbach.Analytic.LowOrder.norm_Fchi0_le_core,
  `Goldbach.Analytic.LowOrder.integral_w34_le,
  `Goldbach.Analytic.LowOrder.inner_integral_XZ_le,
  `Goldbach.Analytic.LowOrder.integrand_le,
  `Goldbach.Analytic.LowOrder.a1z_nonneg,
  `Goldbach.Analytic.LowOrder.l1fun_nonneg,
  `Goldbach.Analytic.LowOrder.two_pi_delta_div_nu,
  `Goldbach.Analytic.LowOrder.term_le,
  `Goldbach.Analytic.LowOrder.P4a2,
  `Goldbach.Analytic.LowOrder.xA,
  `Goldbach.Analytic.LowOrder.Fplus,
  `Goldbach.Analytic.LowOrder.epsA1,
  `Goldbach.Analytic.LowOrder.A1bound,
  `Goldbach.Analytic.LowOrder.i0fun,
  `Goldbach.Analytic.LowOrder.epsI,
  `Goldbach.Analytic.LowOrder.arctan_ge_pi_div_two_sub_inv,
  `Goldbach.Analytic.LowOrder.P4a4,
  `Goldbach.Analytic.LowOrder.logQ_ge_and_Qsq_le,
  `Goldbach.Analytic.LowOrder.P4a5_of_A1bound,
  `Goldbach.Analytic.LowOrder.epsA1_eq_eA1N,
  `Goldbach.Analytic.LowOrder.mul4_le,
  `Goldbach.Analytic.LowOrder.Rcal_one_eq_R1,
  `Goldbach.Analytic.LowOrder.sharp_facts,
  `Goldbach.Analytic.LowOrder.h1fun_le_h1shN,
  `Goldbach.Analytic.LowOrder.ThetaQ_le_fTh,
  `Goldbach.Analytic.LowOrder.XZplus_le_XZN,
  `Goldbach.Analytic.LowOrder.Xhplus_le_XhN,
  `Goldbach.Analytic.LowOrder.XThplus_le_XTN,
  `Goldbach.Analytic.LowOrder.epsI_le_eIN,
  `Goldbach.Analytic.LowOrder.i0fun_le_i0,
  `Goldbach.Analytic.LowOrder.Imaj_of_A1bound,
  `Goldbach.Analytic.LowOrder.E1i,
  `Goldbach.Analytic.LowOrder.integrableOn_exp_neg,
  `Goldbach.Analytic.LowOrder.integrableOn_exp_neg_div,
  `Goldbach.Analytic.LowOrder.E1i_nonneg,
  `Goldbach.Analytic.LowOrder.integrableOn_log_mul_exp,
  `Goldbach.Analytic.LowOrder.hasDerivAt_neg_exp_neg,
  `Goldbach.Analytic.LowOrder.E1i_add_log_add_euler_le,
  `Goldbach.Analytic.LowOrder.integrableOn_inv_mul_add,
  `Goldbach.Analytic.LowOrder.integral_inv_mul_add,
  `Goldbach.Analytic.LowOrder.main_integral_le,
  `Goldbach.Analytic.LowOrder.E1i_le,
  `Goldbach.Analytic.LowOrder.integral_exp_mul_div,
  `Goldbach.Analytic.LowOrder.log_le_frullani,
  `Goldbach.Analytic.LowOrder.Fr,
  `Goldbach.Analytic.LowOrder.summable_Lam_exp,
  `Goldbach.Analytic.LowOrder.summable_Lam_n_exp,
  `Goldbach.Analytic.LowOrder.Fr_nonneg,
  `Goldbach.Analytic.LowOrder.Fr_shift_le,
  `Goldbach.Analytic.LowOrder.Fr_sub_inv_le,
  `Goldbach.Analytic.LowOrder.P4a3,
  `Goldbach.Analytic.LowOrder.A1bound_holds,
  `Goldbach.Analytic.LowOrder.P4a5,
  `Goldbach.Analytic.LowOrder.Imaj_holds]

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

end Goldbach.CheckM7d

-- Goldbach/Analytic/VarP4a2.lean: 17
#print axioms Goldbach.Analytic.LowOrder.l1fun
#print axioms Goldbach.Analytic.LowOrder.h1fun
#print axioms Goldbach.Analytic.LowOrder.XZplus
#print axioms Goldbach.Analytic.LowOrder.Xhplus
#print axioms Goldbach.Analytic.LowOrder.XThplus
#print axioms Goldbach.Analytic.LowOrder.norm_fzeta_sub_inv_le
#print axioms Goldbach.Analytic.LowOrder.Rcal_one_nonneg
#print axioms Goldbach.Analytic.LowOrder.h1fun_nonneg
#print axioms Goldbach.Analytic.LowOrder.norm_Fchi0_le_core
#print axioms Goldbach.Analytic.LowOrder.integral_w34_le
#print axioms Goldbach.Analytic.LowOrder.inner_integral_XZ_le
#print axioms Goldbach.Analytic.LowOrder.integrand_le
#print axioms Goldbach.Analytic.LowOrder.a1z_nonneg
#print axioms Goldbach.Analytic.LowOrder.l1fun_nonneg
#print axioms Goldbach.Analytic.LowOrder.two_pi_delta_div_nu
#print axioms Goldbach.Analytic.LowOrder.term_le
#print axioms Goldbach.Analytic.LowOrder.P4a2
-- Goldbach/Analytic/VarP4a45.lean: 10
#print axioms Goldbach.Analytic.LowOrder.xA
#print axioms Goldbach.Analytic.LowOrder.Fplus
#print axioms Goldbach.Analytic.LowOrder.epsA1
#print axioms Goldbach.Analytic.LowOrder.A1bound
#print axioms Goldbach.Analytic.LowOrder.i0fun
#print axioms Goldbach.Analytic.LowOrder.epsI
#print axioms Goldbach.Analytic.LowOrder.arctan_ge_pi_div_two_sub_inv
#print axioms Goldbach.Analytic.LowOrder.P4a4
#print axioms Goldbach.Analytic.LowOrder.logQ_ge_and_Qsq_le
#print axioms Goldbach.Analytic.LowOrder.P4a5_of_A1bound
-- Goldbach/Analytic/VarImaj.lean: 12
#print axioms Goldbach.Analytic.LowOrder.epsA1_eq_eA1N
#print axioms Goldbach.Analytic.LowOrder.mul4_le
#print axioms Goldbach.Analytic.LowOrder.Rcal_one_eq_R1
#print axioms Goldbach.Analytic.LowOrder.sharp_facts
#print axioms Goldbach.Analytic.LowOrder.h1fun_le_h1shN
#print axioms Goldbach.Analytic.LowOrder.ThetaQ_le_fTh
#print axioms Goldbach.Analytic.LowOrder.XZplus_le_XZN
#print axioms Goldbach.Analytic.LowOrder.Xhplus_le_XhN
#print axioms Goldbach.Analytic.LowOrder.XThplus_le_XTN
#print axioms Goldbach.Analytic.LowOrder.epsI_le_eIN
#print axioms Goldbach.Analytic.LowOrder.i0fun_le_i0
#print axioms Goldbach.Analytic.LowOrder.Imaj_of_A1bound
-- Goldbach/Analytic/VarP4a3.lean: 23
#print axioms Goldbach.Analytic.LowOrder.E1i
#print axioms Goldbach.Analytic.LowOrder.integrableOn_exp_neg
#print axioms Goldbach.Analytic.LowOrder.integrableOn_exp_neg_div
#print axioms Goldbach.Analytic.LowOrder.E1i_nonneg
#print axioms Goldbach.Analytic.LowOrder.integrableOn_log_mul_exp
#print axioms Goldbach.Analytic.LowOrder.hasDerivAt_neg_exp_neg
#print axioms Goldbach.Analytic.LowOrder.E1i_add_log_add_euler_le
#print axioms Goldbach.Analytic.LowOrder.integrableOn_inv_mul_add
#print axioms Goldbach.Analytic.LowOrder.integral_inv_mul_add
#print axioms Goldbach.Analytic.LowOrder.main_integral_le
#print axioms Goldbach.Analytic.LowOrder.E1i_le
#print axioms Goldbach.Analytic.LowOrder.integral_exp_mul_div
#print axioms Goldbach.Analytic.LowOrder.log_le_frullani
#print axioms Goldbach.Analytic.LowOrder.Fr
#print axioms Goldbach.Analytic.LowOrder.summable_Lam_exp
#print axioms Goldbach.Analytic.LowOrder.summable_Lam_n_exp
#print axioms Goldbach.Analytic.LowOrder.Fr_nonneg
#print axioms Goldbach.Analytic.LowOrder.Fr_shift_le
#print axioms Goldbach.Analytic.LowOrder.Fr_sub_inv_le
#print axioms Goldbach.Analytic.LowOrder.P4a3
#print axioms Goldbach.Analytic.LowOrder.A1bound_holds
#print axioms Goldbach.Analytic.LowOrder.P4a5
#print axioms Goldbach.Analytic.LowOrder.Imaj_holds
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
