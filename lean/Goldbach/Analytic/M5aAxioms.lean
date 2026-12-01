/-
Faz 5 Lean M5a (results/faz5_M5a/20261129-120212/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M5a_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM5a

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
  `Goldbach.Analytic.norm_zeroSum_one_le_ZplusZeta,
  `Goldbach.Analytic.measurable_WTh,
  `Goldbach.Analytic.integrableOn_WTh_mul,
  `Goldbach.Analytic.sqrt_pi_div_two_mul_two,
  `Goldbach.Analytic.sqrt_pi_div_two_mul_two_div_pi,
  `Goldbach.Analytic.WTh_le_two_exp,
  `Goldbach.Analytic.one_le_log_q,
  `Goldbach.Analytic.log_q_le_lin,
  `Goldbach.Analytic.int_exp_h_le,
  `Goldbach.Analytic.A6_core,
  `Goldbach.Analytic.ZplusZeta_le_core,
  `Goldbach.Analytic.Zplusq_le_core,
  `Goldbach.Analytic.div_one_add_le_arctan,
  `Goldbach.Analytic.one_div_eps_le,
  `Goldbach.Analytic.Xinat_mono,
  `Goldbach.Analytic.Xinat_le_Xi,
  `Goldbach.Analytic.core_rhs_le_nat,
  `Goldbach.Analytic.A6d_zeta,
  `Goldbach.Analytic.A6d_q,
  `Goldbach.Analytic.core_rhs_le_Xi,
  `Goldbach.Analytic.frak_a_eq,
  `Goldbach.Analytic.A6a_zeta,
  `Goldbach.Analytic.A6b_q,
  `Goldbach.Analytic.core_zero_le,
  `Goldbach.Analytic.A6a_zeta_zero,
  `Goldbach.Analytic.A6b_q_zero,
  `Goldbach.Analytic.a1n_mono,
  `Goldbach.Analytic.z1n_mono,
  `Goldbach.Analytic.A6c,
  `Goldbach.Analytic.A6c_zero,
  `Goldbach.Analytic.curve_segment_le,
  `Goldbach.Analytic.curve_mem,
  `Goldbach.Analytic.segment_mem,
  `Goldbach.Analytic.sq_rpow_quarter,
  `Goldbach.Analytic.kfun_eq,
  `Goldbach.Analytic.kfun_one,
  `Goldbach.Analytic.kfun_le_one,
  `Goldbach.Analytic.hasDerivAt_hfun,
  `Goldbach.Analytic.hfun_le_one,
  `Goldbach.Analytic.hfun_eq,
  `Goldbach.Analytic.curve_weights,
  `Goldbach.Analytic.kapU_pos,
  `Goldbach.Analytic.lamU_pos,
  `Goldbach.Analytic.cbarU_pos,
  `Goldbach.Analytic.n0D1_nonneg,
  `Goldbach.Analytic.n0Zeta_nonneg,
  `Goldbach.Analytic.cAf_n0D1_nonneg,
  `Goldbach.Analytic.cB_nonneg,
  `Goldbach.Analytic.enc_n0D1,
  `Goldbach.Analytic.bBN_mono,
  `Goldbach.Analytic.Zhat_le_split,
  `Goldbach.Analytic.lemmaU_main,
  `Goldbach.Analytic.A8_2,
  `Goldbach.Analytic.integrableOn_exp_Ioi,
  `Goldbach.Analytic.integral_exp_Ioi,
  `Goldbach.Analytic.exp_neg_div_le,
  `Goldbach.Analytic.tail_integrals,
  `Goldbach.Analytic.I_bound,
  `Goldbach.Analytic.inv_sqrt_pi_mul,
  `Goldbach.Analytic.A8_1,
  `Goldbach.Analytic.A8_1_cL11,
  `Goldbach.Analytic.Jsh_mono,
  `Goldbach.Analytic.A8_3,
  `Goldbach.Analytic.Rsh_mono]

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
  `Goldbach.Analytic.norm_zeroSum_one_le_ZplusZeta,
  `Goldbach.Analytic.measurable_WTh,
  `Goldbach.Analytic.integrableOn_WTh_mul,
  `Goldbach.Analytic.sqrt_pi_div_two_mul_two,
  `Goldbach.Analytic.sqrt_pi_div_two_mul_two_div_pi,
  `Goldbach.Analytic.WTh_le_two_exp,
  `Goldbach.Analytic.one_le_log_q,
  `Goldbach.Analytic.log_q_le_lin,
  `Goldbach.Analytic.int_exp_h_le,
  `Goldbach.Analytic.A6_core,
  `Goldbach.Analytic.ZplusZeta_le_core,
  `Goldbach.Analytic.Zplusq_le_core,
  `Goldbach.Analytic.div_one_add_le_arctan,
  `Goldbach.Analytic.one_div_eps_le,
  `Goldbach.Analytic.Xinat_mono,
  `Goldbach.Analytic.Xinat_le_Xi,
  `Goldbach.Analytic.core_rhs_le_nat,
  `Goldbach.Analytic.A6d_zeta,
  `Goldbach.Analytic.A6d_q,
  `Goldbach.Analytic.core_rhs_le_Xi,
  `Goldbach.Analytic.frak_a_eq,
  `Goldbach.Analytic.A6a_zeta,
  `Goldbach.Analytic.A6b_q,
  `Goldbach.Analytic.core_zero_le,
  `Goldbach.Analytic.A6a_zeta_zero,
  `Goldbach.Analytic.A6b_q_zero,
  `Goldbach.Analytic.a1n_mono,
  `Goldbach.Analytic.z1n_mono,
  `Goldbach.Analytic.A6c,
  `Goldbach.Analytic.A6c_zero,
  `Goldbach.Analytic.curve_segment_le,
  `Goldbach.Analytic.curve_mem,
  `Goldbach.Analytic.segment_mem,
  `Goldbach.Analytic.sq_rpow_quarter,
  `Goldbach.Analytic.kfun_eq,
  `Goldbach.Analytic.kfun_one,
  `Goldbach.Analytic.kfun_le_one,
  `Goldbach.Analytic.hasDerivAt_hfun,
  `Goldbach.Analytic.hfun_le_one,
  `Goldbach.Analytic.hfun_eq,
  `Goldbach.Analytic.curve_weights,
  `Goldbach.Analytic.kapU_pos,
  `Goldbach.Analytic.lamU_pos,
  `Goldbach.Analytic.cbarU_pos,
  `Goldbach.Analytic.n0D1_nonneg,
  `Goldbach.Analytic.n0Zeta_nonneg,
  `Goldbach.Analytic.cAf_n0D1_nonneg,
  `Goldbach.Analytic.cB_nonneg,
  `Goldbach.Analytic.enc_n0D1,
  `Goldbach.Analytic.bBN_mono,
  `Goldbach.Analytic.Zhat_le_split,
  `Goldbach.Analytic.lemmaU_main,
  `Goldbach.Analytic.A8_2,
  `Goldbach.Analytic.integrableOn_exp_Ioi,
  `Goldbach.Analytic.integral_exp_Ioi,
  `Goldbach.Analytic.exp_neg_div_le,
  `Goldbach.Analytic.tail_integrals,
  `Goldbach.Analytic.I_bound,
  `Goldbach.Analytic.inv_sqrt_pi_mul,
  `Goldbach.Analytic.A8_1,
  `Goldbach.Analytic.A8_1_cL11,
  `Goldbach.Analytic.Jsh_mono,
  `Goldbach.Analytic.A8_3,
  `Goldbach.Analytic.Rsh_mono]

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

end Goldbach.CheckM5a

-- Goldbach/Analytic/ZeroMajorantsA6.lean: 30
#print axioms Goldbach.Analytic.norm_zeroSum_one_le_ZplusZeta
#print axioms Goldbach.Analytic.measurable_WTh
#print axioms Goldbach.Analytic.integrableOn_WTh_mul
#print axioms Goldbach.Analytic.sqrt_pi_div_two_mul_two
#print axioms Goldbach.Analytic.sqrt_pi_div_two_mul_two_div_pi
#print axioms Goldbach.Analytic.WTh_le_two_exp
#print axioms Goldbach.Analytic.one_le_log_q
#print axioms Goldbach.Analytic.log_q_le_lin
#print axioms Goldbach.Analytic.int_exp_h_le
#print axioms Goldbach.Analytic.A6_core
#print axioms Goldbach.Analytic.ZplusZeta_le_core
#print axioms Goldbach.Analytic.Zplusq_le_core
#print axioms Goldbach.Analytic.div_one_add_le_arctan
#print axioms Goldbach.Analytic.one_div_eps_le
#print axioms Goldbach.Analytic.Xinat_mono
#print axioms Goldbach.Analytic.Xinat_le_Xi
#print axioms Goldbach.Analytic.core_rhs_le_nat
#print axioms Goldbach.Analytic.A6d_zeta
#print axioms Goldbach.Analytic.A6d_q
#print axioms Goldbach.Analytic.core_rhs_le_Xi
#print axioms Goldbach.Analytic.frak_a_eq
#print axioms Goldbach.Analytic.A6a_zeta
#print axioms Goldbach.Analytic.A6b_q
#print axioms Goldbach.Analytic.core_zero_le
#print axioms Goldbach.Analytic.A6a_zeta_zero
#print axioms Goldbach.Analytic.A6b_q_zero
#print axioms Goldbach.Analytic.a1n_mono
#print axioms Goldbach.Analytic.z1n_mono
#print axioms Goldbach.Analytic.A6c
#print axioms Goldbach.Analytic.A6c_zero
-- Goldbach/Analytic/CurveSegment.lean: 3
#print axioms Goldbach.Analytic.curve_segment_le
#print axioms Goldbach.Analytic.curve_mem
#print axioms Goldbach.Analytic.segment_mem
-- Goldbach/Analytic/LemmaUAnalytic.lean: 20
#print axioms Goldbach.Analytic.sq_rpow_quarter
#print axioms Goldbach.Analytic.kfun_eq
#print axioms Goldbach.Analytic.kfun_one
#print axioms Goldbach.Analytic.kfun_le_one
#print axioms Goldbach.Analytic.hasDerivAt_hfun
#print axioms Goldbach.Analytic.hfun_le_one
#print axioms Goldbach.Analytic.hfun_eq
#print axioms Goldbach.Analytic.curve_weights
#print axioms Goldbach.Analytic.kapU_pos
#print axioms Goldbach.Analytic.lamU_pos
#print axioms Goldbach.Analytic.cbarU_pos
#print axioms Goldbach.Analytic.n0D1_nonneg
#print axioms Goldbach.Analytic.n0Zeta_nonneg
#print axioms Goldbach.Analytic.cAf_n0D1_nonneg
#print axioms Goldbach.Analytic.cB_nonneg
#print axioms Goldbach.Analytic.enc_n0D1
#print axioms Goldbach.Analytic.bBN_mono
#print axioms Goldbach.Analytic.Zhat_le_split
#print axioms Goldbach.Analytic.lemmaU_main
#print axioms Goldbach.Analytic.A8_2
-- Goldbach/Analytic/A8Jsharp.lean: 11
#print axioms Goldbach.Analytic.integrableOn_exp_Ioi
#print axioms Goldbach.Analytic.integral_exp_Ioi
#print axioms Goldbach.Analytic.exp_neg_div_le
#print axioms Goldbach.Analytic.tail_integrals
#print axioms Goldbach.Analytic.I_bound
#print axioms Goldbach.Analytic.inv_sqrt_pi_mul
#print axioms Goldbach.Analytic.A8_1
#print axioms Goldbach.Analytic.A8_1_cL11
#print axioms Goldbach.Analytic.Jsh_mono
#print axioms Goldbach.Analytic.A8_3
#print axioms Goldbach.Analytic.Rsh_mono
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
