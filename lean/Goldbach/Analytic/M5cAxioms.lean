/-
Faz 5 Lean M5c (results/faz5_M5c/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M5c_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM5c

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
  `Goldbach.Analytic.tau,
  `Goldbach.Analytic.chi_neg_one_sq,
  `Goldbach.Analytic.tau_mul_tau_inv,
  `Goldbach.Analytic.conj_tau_of_isPrimitive,
  `Goldbach.Analytic.tau_mul_conj_of_isPrimitive,
  `Goldbach.Analytic.norm_tau_of_isPrimitive,
  `Goldbach.Analytic.norm_tau_inv,
  `Goldbach.Analytic.eM,
  `Goldbach.Analytic.stdAddChar_natCast,
  `Goldbach.Analytic.sum_zmod_eq_sum_range,
  `Goldbach.Analytic.tau_eq_sum_range,
  `Goldbach.Analytic.changeLevel_natCast,
  `Goldbach.Analytic.coprime_indicator,
  `Goldbach.Analytic.sum_range_mul,
  `Goldbach.Analytic.Ssum,
  `Goldbach.Analytic.eM_mul_add,
  `Goldbach.Analytic.sum_eM_eq_zero,
  `Goldbach.Analytic.Ssum_eq,
  `Goldbach.Analytic.tau_changeLevel,
  `Goldbach.Analytic.tau_eq_primitive,
  `Goldbach.Analytic.norm_tau_le_sqrt_conductor,
  `Goldbach.Analytic.norm_tau_le_sqrt,
  `Goldbach.Analytic.gq,
  `Goldbach.Analytic.gq_nonneg,
  `Goldbach.Analytic.card_chars,
  `Goldbach.Analytic.gq_le_sqrt,
  `Goldbach.Analytic.inv_apply_unit,
  `Goldbach.Analytic.sum_inv_mul_tau,
  `Goldbach.Analytic.sum_inv_mul_tau_nat,
  `Goldbach.Analytic.tau_one,
  `Goldbach.Analytic.instNeZeroConductor,
  `Goldbach.Analytic.LFunction_inv_conj,
  `Goldbach.Analytic.analyticOrderAt_conj_comp,
  `Goldbach.Analytic.zeroMult_inv_conj,
  `Goldbach.Analytic.achi_inv,
  `Goldbach.Analytic.Zchi_inv,
  `Goldbach.Analytic.summable_mult_wTh,
  `Goldbach.Analytic.achi_add_achi_inv,
  `Goldbach.Analytic.heq_of_changeLevel,
  `Goldbach.Analytic.achi_heq,
  `Goldbach.Analytic.achi_primitive_inv,
  `Goldbach.Analytic.isPrimitive_primitive_inv,
  `Goldbach.Analytic.weighted_achi_eq,
  `Goldbach.Analytic.lemma62_6,
  `Goldbach.Analytic.lemma62_6_sqrt,
  `Goldbach.Analytic.LowOrder.Sp,
  `Goldbach.Analytic.LowOrder.ThetaAbs,
  `Goldbach.Analytic.LowOrder.ThetaQA,
  `Goldbach.Analytic.LowOrder.fGen,
  `Goldbach.Analytic.LowOrder.nu_pos_of,
  `Goldbach.Analytic.LowOrder.logp_Sp_le,
  `Goldbach.Analytic.LowOrder.ThetaAbs_le_ThetaPlus,
  `Goldbach.Analytic.LowOrder.norm_cexp_neg_nat_mul,
  `Goldbach.Analytic.LowOrder.vonMangoldt_le_self,
  `Goldbach.Analytic.LowOrder.summable_of_norm_le_vonMangoldt,
  `Goldbach.Analytic.LowOrder.norm_eM,
  `Goldbach.Analytic.LowOrder.norm_tsum_noncoprime_le,
  `Goldbach.Analytic.LowOrder.norm_ThetaQA_le_abs,
  `Goldbach.Analytic.LowOrder.norm_ThetaQA_le,
  `Goldbach.Analytic.LowOrder.summable_coef,
  `Goldbach.Analytic.LowOrder.P3a_decomp,
  `Goldbach.Analytic.LowOrder.fGen_arc,
  `Goldbach.Analytic.LowOrder.P3a_main,
  `Goldbach.Analytic.LowOrder.P3b_1]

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
  `Goldbach.Analytic.tau,
  `Goldbach.Analytic.chi_neg_one_sq,
  `Goldbach.Analytic.tau_mul_tau_inv,
  `Goldbach.Analytic.conj_tau_of_isPrimitive,
  `Goldbach.Analytic.tau_mul_conj_of_isPrimitive,
  `Goldbach.Analytic.norm_tau_of_isPrimitive,
  `Goldbach.Analytic.norm_tau_inv,
  `Goldbach.Analytic.eM,
  `Goldbach.Analytic.stdAddChar_natCast,
  `Goldbach.Analytic.sum_zmod_eq_sum_range,
  `Goldbach.Analytic.tau_eq_sum_range,
  `Goldbach.Analytic.changeLevel_natCast,
  `Goldbach.Analytic.coprime_indicator,
  `Goldbach.Analytic.sum_range_mul,
  `Goldbach.Analytic.Ssum,
  `Goldbach.Analytic.eM_mul_add,
  `Goldbach.Analytic.sum_eM_eq_zero,
  `Goldbach.Analytic.Ssum_eq,
  `Goldbach.Analytic.tau_changeLevel,
  `Goldbach.Analytic.tau_eq_primitive,
  `Goldbach.Analytic.norm_tau_le_sqrt_conductor,
  `Goldbach.Analytic.norm_tau_le_sqrt,
  `Goldbach.Analytic.gq,
  `Goldbach.Analytic.gq_nonneg,
  `Goldbach.Analytic.card_chars,
  `Goldbach.Analytic.gq_le_sqrt,
  `Goldbach.Analytic.inv_apply_unit,
  `Goldbach.Analytic.sum_inv_mul_tau,
  `Goldbach.Analytic.sum_inv_mul_tau_nat,
  `Goldbach.Analytic.tau_one,
  `Goldbach.Analytic.instNeZeroConductor,
  `Goldbach.Analytic.LFunction_inv_conj,
  `Goldbach.Analytic.analyticOrderAt_conj_comp,
  `Goldbach.Analytic.zeroMult_inv_conj,
  `Goldbach.Analytic.achi_inv,
  `Goldbach.Analytic.Zchi_inv,
  `Goldbach.Analytic.summable_mult_wTh,
  `Goldbach.Analytic.achi_add_achi_inv,
  `Goldbach.Analytic.heq_of_changeLevel,
  `Goldbach.Analytic.achi_heq,
  `Goldbach.Analytic.achi_primitive_inv,
  `Goldbach.Analytic.isPrimitive_primitive_inv,
  `Goldbach.Analytic.weighted_achi_eq,
  `Goldbach.Analytic.lemma62_6,
  `Goldbach.Analytic.lemma62_6_sqrt,
  `Goldbach.Analytic.LowOrder.Sp,
  `Goldbach.Analytic.LowOrder.ThetaAbs,
  `Goldbach.Analytic.LowOrder.ThetaQA,
  `Goldbach.Analytic.LowOrder.fGen,
  `Goldbach.Analytic.LowOrder.nu_pos_of,
  `Goldbach.Analytic.LowOrder.logp_Sp_le,
  `Goldbach.Analytic.LowOrder.ThetaAbs_le_ThetaPlus,
  `Goldbach.Analytic.LowOrder.norm_cexp_neg_nat_mul,
  `Goldbach.Analytic.LowOrder.vonMangoldt_le_self,
  `Goldbach.Analytic.LowOrder.summable_of_norm_le_vonMangoldt,
  `Goldbach.Analytic.LowOrder.norm_eM,
  `Goldbach.Analytic.LowOrder.norm_tsum_noncoprime_le,
  `Goldbach.Analytic.LowOrder.norm_ThetaQA_le_abs,
  `Goldbach.Analytic.LowOrder.norm_ThetaQA_le,
  `Goldbach.Analytic.LowOrder.summable_coef,
  `Goldbach.Analytic.LowOrder.P3a_decomp,
  `Goldbach.Analytic.LowOrder.fGen_arc,
  `Goldbach.Analytic.LowOrder.P3a_main,
  `Goldbach.Analytic.LowOrder.P3b_1]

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

end Goldbach.CheckM5c

-- Goldbach/Analytic/GaussSums.lean: 30
#print axioms Goldbach.Analytic.tau
#print axioms Goldbach.Analytic.chi_neg_one_sq
#print axioms Goldbach.Analytic.tau_mul_tau_inv
#print axioms Goldbach.Analytic.conj_tau_of_isPrimitive
#print axioms Goldbach.Analytic.tau_mul_conj_of_isPrimitive
#print axioms Goldbach.Analytic.norm_tau_of_isPrimitive
#print axioms Goldbach.Analytic.norm_tau_inv
#print axioms Goldbach.Analytic.eM
#print axioms Goldbach.Analytic.stdAddChar_natCast
#print axioms Goldbach.Analytic.sum_zmod_eq_sum_range
#print axioms Goldbach.Analytic.tau_eq_sum_range
#print axioms Goldbach.Analytic.changeLevel_natCast
#print axioms Goldbach.Analytic.coprime_indicator
#print axioms Goldbach.Analytic.sum_range_mul
#print axioms Goldbach.Analytic.Ssum
#print axioms Goldbach.Analytic.eM_mul_add
#print axioms Goldbach.Analytic.sum_eM_eq_zero
#print axioms Goldbach.Analytic.Ssum_eq
#print axioms Goldbach.Analytic.tau_changeLevel
#print axioms Goldbach.Analytic.tau_eq_primitive
#print axioms Goldbach.Analytic.norm_tau_le_sqrt_conductor
#print axioms Goldbach.Analytic.norm_tau_le_sqrt
#print axioms Goldbach.Analytic.gq
#print axioms Goldbach.Analytic.gq_nonneg
#print axioms Goldbach.Analytic.card_chars
#print axioms Goldbach.Analytic.gq_le_sqrt
#print axioms Goldbach.Analytic.inv_apply_unit
#print axioms Goldbach.Analytic.sum_inv_mul_tau
#print axioms Goldbach.Analytic.sum_inv_mul_tau_nat
#print axioms Goldbach.Analytic.tau_one
-- Goldbach/Analytic/ZeroSumsConj.lean: 15
#print axioms Goldbach.Analytic.instNeZeroConductor
#print axioms Goldbach.Analytic.LFunction_inv_conj
#print axioms Goldbach.Analytic.analyticOrderAt_conj_comp
#print axioms Goldbach.Analytic.zeroMult_inv_conj
#print axioms Goldbach.Analytic.achi_inv
#print axioms Goldbach.Analytic.Zchi_inv
#print axioms Goldbach.Analytic.summable_mult_wTh
#print axioms Goldbach.Analytic.achi_add_achi_inv
#print axioms Goldbach.Analytic.heq_of_changeLevel
#print axioms Goldbach.Analytic.achi_heq
#print axioms Goldbach.Analytic.achi_primitive_inv
#print axioms Goldbach.Analytic.isPrimitive_primitive_inv
#print axioms Goldbach.Analytic.weighted_achi_eq
#print axioms Goldbach.Analytic.lemma62_6
#print axioms Goldbach.Analytic.lemma62_6_sqrt
-- Goldbach/Analytic/ThetaBound.lean: 19
#print axioms Goldbach.Analytic.LowOrder.Sp
#print axioms Goldbach.Analytic.LowOrder.ThetaAbs
#print axioms Goldbach.Analytic.LowOrder.ThetaQA
#print axioms Goldbach.Analytic.LowOrder.fGen
#print axioms Goldbach.Analytic.LowOrder.nu_pos_of
#print axioms Goldbach.Analytic.LowOrder.logp_Sp_le
#print axioms Goldbach.Analytic.LowOrder.ThetaAbs_le_ThetaPlus
#print axioms Goldbach.Analytic.LowOrder.norm_cexp_neg_nat_mul
#print axioms Goldbach.Analytic.LowOrder.vonMangoldt_le_self
#print axioms Goldbach.Analytic.LowOrder.summable_of_norm_le_vonMangoldt
#print axioms Goldbach.Analytic.LowOrder.norm_eM
#print axioms Goldbach.Analytic.LowOrder.norm_tsum_noncoprime_le
#print axioms Goldbach.Analytic.LowOrder.norm_ThetaQA_le_abs
#print axioms Goldbach.Analytic.LowOrder.norm_ThetaQA_le
#print axioms Goldbach.Analytic.LowOrder.summable_coef
#print axioms Goldbach.Analytic.LowOrder.P3a_decomp
#print axioms Goldbach.Analytic.LowOrder.fGen_arc
#print axioms Goldbach.Analytic.LowOrder.P3a_main
#print axioms Goldbach.Analytic.LowOrder.P3b_1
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
