/-
Faz 5 Lean M7c (results/faz5_M7c/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M7c_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM7c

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
  `Goldbach.Analytic.LowOrder.uOf_eq_div_nu,
  `Goldbach.Analytic.LowOrder.Jvar_formula,
  `Goldbach.Analytic.LowOrder.Ucore,
  `Goldbach.Analytic.LowOrder.ThetaQ,
  `Goldbach.Analytic.LowOrder.hQfun,
  `Goldbach.Analytic.LowOrder.Hcore,
  `Goldbach.Analytic.LowOrder.hQfun_eq,
  `Goldbach.Analytic.LowOrder.Ucore_pos,
  `Goldbach.Analytic.LowOrder.ThetaQ_nonneg,
  `Goldbach.Analytic.LowOrder.Hcore_nonneg,
  `Goldbach.Analytic.LowOrder.ThetaPlus_le_ThetaQ,
  `Goldbach.Analytic.LowOrder.core_facts,
  `Goldbach.Analytic.LowOrder.norm_Fbar_le_core,
  `Goldbach.Analytic.LowOrder.E_core_decomp,
  `Goldbach.Analytic.LowOrder.sum_coprime_inv_mul_char,
  `Goldbach.Analytic.LowOrder.sum_coprime_norm_sq_charSum,
  `Goldbach.Analytic.LowOrder.achi_nonneg,
  `Goldbach.Analytic.LowOrder.Zchi_nonneg',
  `Goldbach.Analytic.LowOrder.sum_tau_sq_achi_sq_le,
  `Goldbach.Analytic.LowOrder.sqrt_sum_add_sq_le,
  `Goldbach.Analytic.LowOrder.P4e2,
  `Goldbach.Analytic.LowOrder.lstar,
  `Goldbach.Analytic.LowOrder.KZ,
  `Goldbach.Analytic.LowOrder.JZplus,
  `Goldbach.Analytic.LowOrder.JHplus,
  `Goldbach.Analytic.LowOrder.JZplus_eq,
  `Goldbach.Analytic.LowOrder.add_sq_le_weighted,
  `Goldbach.Analytic.LowOrder.le_add_sq_of_forall,
  `Goldbach.Analytic.LowOrder.rpow_neg_three_halves,
  `Goldbach.Analytic.LowOrder.continuous_w3,
  `Goldbach.Analytic.LowOrder.continuous_w1,
  `Goldbach.Analytic.LowOrder.hasDerivAt_w3_anti,
  `Goldbach.Analytic.LowOrder.integral_w3_le,
  `Goldbach.Analytic.LowOrder.integral_w1,
  `Goldbach.Analytic.LowOrder.inner_integral_le,
  `Goldbach.Analytic.LowOrder.cAf_nonneg,
  `Goldbach.Analytic.LowOrder.a1n_nonneg,
  `Goldbach.Analytic.LowOrder.lstar_nonneg,
  `Goldbach.Analytic.LowOrder.Zhat_core_le,
  `Goldbach.Analytic.LowOrder.continuous_normYb,
  `Goldbach.Analytic.LowOrder.hQfun_nonneg,
  `Goldbach.Analytic.LowOrder.KZ_nonneg,
  `Goldbach.Analytic.LowOrder.core_integral_le,
  `Goldbach.Analytic.LowOrder.sum_mu_sq_div_totient_le,
  `Goldbach.Analytic.LowOrder.P4e3,
  `Goldbach.Analytic.LowOrder.arsinh_le_log,
  `Goldbach.Analytic.LowOrder.log_le_half_add,
  `Goldbach.Analytic.LowOrder.Ucore_le,
  `Goldbach.Analytic.LowOrder.hQfun_le_hQN,
  `Goldbach.Analytic.LowOrder.JHplus_le_JHN,
  `Goldbach.Analytic.LowOrder.JZplus_le_JZN,
  `Goldbach.Analytic.LowOrder.Jmaj_holds]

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
  `Goldbach.Analytic.LowOrder.uOf_eq_div_nu,
  `Goldbach.Analytic.LowOrder.Jvar_formula,
  `Goldbach.Analytic.LowOrder.Ucore,
  `Goldbach.Analytic.LowOrder.ThetaQ,
  `Goldbach.Analytic.LowOrder.hQfun,
  `Goldbach.Analytic.LowOrder.Hcore,
  `Goldbach.Analytic.LowOrder.hQfun_eq,
  `Goldbach.Analytic.LowOrder.Ucore_pos,
  `Goldbach.Analytic.LowOrder.ThetaQ_nonneg,
  `Goldbach.Analytic.LowOrder.Hcore_nonneg,
  `Goldbach.Analytic.LowOrder.ThetaPlus_le_ThetaQ,
  `Goldbach.Analytic.LowOrder.core_facts,
  `Goldbach.Analytic.LowOrder.norm_Fbar_le_core,
  `Goldbach.Analytic.LowOrder.E_core_decomp,
  `Goldbach.Analytic.LowOrder.sum_coprime_inv_mul_char,
  `Goldbach.Analytic.LowOrder.sum_coprime_norm_sq_charSum,
  `Goldbach.Analytic.LowOrder.achi_nonneg,
  `Goldbach.Analytic.LowOrder.Zchi_nonneg',
  `Goldbach.Analytic.LowOrder.sum_tau_sq_achi_sq_le,
  `Goldbach.Analytic.LowOrder.sqrt_sum_add_sq_le,
  `Goldbach.Analytic.LowOrder.P4e2,
  `Goldbach.Analytic.LowOrder.lstar,
  `Goldbach.Analytic.LowOrder.KZ,
  `Goldbach.Analytic.LowOrder.JZplus,
  `Goldbach.Analytic.LowOrder.JHplus,
  `Goldbach.Analytic.LowOrder.JZplus_eq,
  `Goldbach.Analytic.LowOrder.add_sq_le_weighted,
  `Goldbach.Analytic.LowOrder.le_add_sq_of_forall,
  `Goldbach.Analytic.LowOrder.rpow_neg_three_halves,
  `Goldbach.Analytic.LowOrder.continuous_w3,
  `Goldbach.Analytic.LowOrder.continuous_w1,
  `Goldbach.Analytic.LowOrder.hasDerivAt_w3_anti,
  `Goldbach.Analytic.LowOrder.integral_w3_le,
  `Goldbach.Analytic.LowOrder.integral_w1,
  `Goldbach.Analytic.LowOrder.inner_integral_le,
  `Goldbach.Analytic.LowOrder.cAf_nonneg,
  `Goldbach.Analytic.LowOrder.a1n_nonneg,
  `Goldbach.Analytic.LowOrder.lstar_nonneg,
  `Goldbach.Analytic.LowOrder.Zhat_core_le,
  `Goldbach.Analytic.LowOrder.continuous_normYb,
  `Goldbach.Analytic.LowOrder.hQfun_nonneg,
  `Goldbach.Analytic.LowOrder.KZ_nonneg,
  `Goldbach.Analytic.LowOrder.core_integral_le,
  `Goldbach.Analytic.LowOrder.sum_mu_sq_div_totient_le,
  `Goldbach.Analytic.LowOrder.P4e3,
  `Goldbach.Analytic.LowOrder.arsinh_le_log,
  `Goldbach.Analytic.LowOrder.log_le_half_add,
  `Goldbach.Analytic.LowOrder.Ucore_le,
  `Goldbach.Analytic.LowOrder.hQfun_le_hQN,
  `Goldbach.Analytic.LowOrder.JHplus_le_JHN,
  `Goldbach.Analytic.LowOrder.JZplus_le_JZN,
  `Goldbach.Analytic.LowOrder.Jmaj_holds]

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

end Goldbach.CheckM7c

-- Goldbach/Analytic/VarP4e.lean: 21
#print axioms Goldbach.Analytic.LowOrder.uOf_eq_div_nu
#print axioms Goldbach.Analytic.LowOrder.Jvar_formula
#print axioms Goldbach.Analytic.LowOrder.Ucore
#print axioms Goldbach.Analytic.LowOrder.ThetaQ
#print axioms Goldbach.Analytic.LowOrder.hQfun
#print axioms Goldbach.Analytic.LowOrder.Hcore
#print axioms Goldbach.Analytic.LowOrder.hQfun_eq
#print axioms Goldbach.Analytic.LowOrder.Ucore_pos
#print axioms Goldbach.Analytic.LowOrder.ThetaQ_nonneg
#print axioms Goldbach.Analytic.LowOrder.Hcore_nonneg
#print axioms Goldbach.Analytic.LowOrder.ThetaPlus_le_ThetaQ
#print axioms Goldbach.Analytic.LowOrder.core_facts
#print axioms Goldbach.Analytic.LowOrder.norm_Fbar_le_core
#print axioms Goldbach.Analytic.LowOrder.E_core_decomp
#print axioms Goldbach.Analytic.LowOrder.sum_coprime_inv_mul_char
#print axioms Goldbach.Analytic.LowOrder.sum_coprime_norm_sq_charSum
#print axioms Goldbach.Analytic.LowOrder.achi_nonneg
#print axioms Goldbach.Analytic.LowOrder.Zchi_nonneg'
#print axioms Goldbach.Analytic.LowOrder.sum_tau_sq_achi_sq_le
#print axioms Goldbach.Analytic.LowOrder.sqrt_sum_add_sq_le
#print axioms Goldbach.Analytic.LowOrder.P4e2
-- Goldbach/Analytic/VarP4e3.lean: 31
#print axioms Goldbach.Analytic.LowOrder.lstar
#print axioms Goldbach.Analytic.LowOrder.KZ
#print axioms Goldbach.Analytic.LowOrder.JZplus
#print axioms Goldbach.Analytic.LowOrder.JHplus
#print axioms Goldbach.Analytic.LowOrder.JZplus_eq
#print axioms Goldbach.Analytic.LowOrder.add_sq_le_weighted
#print axioms Goldbach.Analytic.LowOrder.le_add_sq_of_forall
#print axioms Goldbach.Analytic.LowOrder.rpow_neg_three_halves
#print axioms Goldbach.Analytic.LowOrder.continuous_w3
#print axioms Goldbach.Analytic.LowOrder.continuous_w1
#print axioms Goldbach.Analytic.LowOrder.hasDerivAt_w3_anti
#print axioms Goldbach.Analytic.LowOrder.integral_w3_le
#print axioms Goldbach.Analytic.LowOrder.integral_w1
#print axioms Goldbach.Analytic.LowOrder.inner_integral_le
#print axioms Goldbach.Analytic.LowOrder.cAf_nonneg
#print axioms Goldbach.Analytic.LowOrder.a1n_nonneg
#print axioms Goldbach.Analytic.LowOrder.lstar_nonneg
#print axioms Goldbach.Analytic.LowOrder.Zhat_core_le
#print axioms Goldbach.Analytic.LowOrder.continuous_normYb
#print axioms Goldbach.Analytic.LowOrder.hQfun_nonneg
#print axioms Goldbach.Analytic.LowOrder.KZ_nonneg
#print axioms Goldbach.Analytic.LowOrder.core_integral_le
#print axioms Goldbach.Analytic.LowOrder.sum_mu_sq_div_totient_le
#print axioms Goldbach.Analytic.LowOrder.P4e3
#print axioms Goldbach.Analytic.LowOrder.arsinh_le_log
#print axioms Goldbach.Analytic.LowOrder.log_le_half_add
#print axioms Goldbach.Analytic.LowOrder.Ucore_le
#print axioms Goldbach.Analytic.LowOrder.hQfun_le_hQN
#print axioms Goldbach.Analytic.LowOrder.JHplus_le_JHN
#print axioms Goldbach.Analytic.LowOrder.JZplus_le_JZN
#print axioms Goldbach.Analytic.LowOrder.Jmaj_holds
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
