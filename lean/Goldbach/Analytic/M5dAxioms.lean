/-
Faz 5 Lean M5d (results/faz5_M5d/<STAMP>/prereg.md): `#print axioms` for every declaration of the Lean files
added in this round (each once) and regressions; DEEPCHECK positive control, STMTEQ_NEG negative control; meta checks HYPCHECK (whole type, conclusion included, transitive
through `Goldbach.*` Prop-valued definitions), DEEPCHECK, ALLBMOR, COE, STMTEQ, BRIDGE_TYPE, BINDERS
(see code/scripts/faz5_M5d_axioms_gen.py). Generated; do not edit by hand.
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
import Goldbach.Cert.Close2cBasic
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.CheckM5d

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
  `Goldbach.Analytic.Farey.Fset,
  `Goldbach.Analytic.Farey.mem_Fset,
  `Goldbach.Analytic.Farey.zero_mem,
  `Goldbach.Analytic.Farey.one_mem,
  `Goldbach.Analytic.Farey.succ,
  `Goldbach.Analytic.Farey.pred,
  `Goldbach.Analytic.Farey.succ_spec,
  `Goldbach.Analytic.Farey.pred_spec,
  `Goldbach.Analytic.Farey.Cons,
  `Goldbach.Analytic.Farey.cons_succ,
  `Goldbach.Analytic.Farey.cons_pred,
  `Goldbach.Analytic.Farey.Cons.lt_one,
  `Goldbach.Analytic.Farey.Cons.pos,
  `Goldbach.Analytic.Farey.Cons.succ_eq,
  `Goldbach.Analytic.Farey.Cons.pred_eq,
  `Goldbach.Analytic.Farey.consecutive,
  `Goldbach.Analytic.Farey.consecutive_det,
  `Goldbach.Analytic.Farey.consecutive_den_add,
  `Goldbach.Analytic.Farey.den_pred_one,
  `Goldbach.Analytic.Farey.cons_den_add_lt,
  `Goldbach.Analytic.Farey.Fpt,
  `Goldbach.Analytic.Farey.mem_Fpt,
  `Goldbach.Analytic.Farey.qplus,
  `Goldbach.Analytic.Farey.qminus,
  `Goldbach.Analytic.Farey.lo,
  `Goldbach.Analytic.Farey.hi,
  `Goldbach.Analytic.Farey.arc,
  `Goldbach.Analytic.Farey.delta,
  `Goldbach.Analytic.Farey.core,
  `Goldbach.Analytic.Farey.den_pos_real,
  `Goldbach.Analytic.Farey.hi_pos,
  `Goldbach.Analytic.Farey.lo_neg,
  `Goldbach.Analytic.Farey.cons_mid,
  `Goldbach.Analytic.Farey.lo_eq_hi_pred,
  `Goldbach.Analytic.Farey.hi_pred_one,
  `Goldbach.Analytic.Farey.hi_lt_succ,
  `Goldbach.Analytic.Farey.arc_in_domain,
  `Goldbach.Analytic.Farey.arc_sep,
  `Goldbach.Analytic.Farey.arc_exists,
  `Goldbach.Analytic.Farey.arc_unique_k,
  `Goldbach.Analytic.Farey.arc_unique,
  `Goldbach.Analytic.Farey.den_add_qminus,
  `Goldbach.Analytic.Farey.den_add_qplus,
  `Goldbach.Analytic.Farey.arc_beta_le,
  `Goldbach.Analytic.Farey.core_lt_arc,
  `Goldbach.Analytic.Farey.core_subset_arc,
  `Goldbach.Analytic.Farey.core_disjoint,
  `Goldbach.Analytic.Farey.gap_beta,
  `Goldbach.Analytic.Farey.Yb,
  `Goldbach.Analytic.Farey.cb,
  `Goldbach.Analytic.Farey.Mfun,
  `Goldbach.Analytic.Farey.Yb_re,
  `Goldbach.Analytic.Farey.Yb_im,
  `Goldbach.Analytic.Farey.nu_le_norm_Yb,
  `Goldbach.Analytic.Farey.beta_le_norm_Yb,
  `Goldbach.Analytic.Farey.Yb_ne_zero,
  `Goldbach.Analytic.Farey.delta_le_quarter,
  `Goldbach.Analytic.Farey.round_eq_zero_of,
  `Goldbach.Analytic.Farey.cb_rep,
  `Goldbach.Analytic.Farey.cb_of_rep,
  `Goldbach.Analytic.Farey.cb_add_one,
  `Goldbach.Analytic.Farey.mem_core_iff,
  `Goldbach.Analytic.Farey.Mfun_core,
  `Goldbach.Analytic.Farey.Mfun_gap,
  `Goldbach.Analytic.Farey.Mfun_eq_zero,
  `Goldbach.Analytic.Farey.measurable_Mfun,
  `Goldbach.Analytic.Farey.norm_Mfun_le,
  `Goldbach.Analytic.Farey.Mfun_periodic,
  `Goldbach.Analytic.LowOrder.fGen_periodic,
  `Goldbach.Analytic.LowOrder.summable_fGen,
  `Goldbach.Analytic.LowOrder.norm_fGen_term,
  `Goldbach.Analytic.LowOrder.fGen_tendstoUniformly,
  `Goldbach.Analytic.LowOrder.Efun,
  `Goldbach.Analytic.LowOrder.Efun_periodic,
  `Goldbach.Analytic.LowOrder.EonT,
  `Goldbach.Analytic.LowOrder.EonT_coe,
  `Goldbach.Analytic.LowOrder.uOf,
  `Goldbach.Analytic.LowOrder.uOf_nonneg,
  `Goldbach.Analytic.LowOrder.nu_mul,
  `Goldbach.Analytic.LowOrder.norm_Yb,
  `Goldbach.Analytic.LowOrder.abs_arg_Yb,
  `Goldbach.Analytic.LowOrder.norm_Yb_rpow,
  `Goldbach.Analytic.LowOrder.uOf_le_ua,
  `Goldbach.Analytic.LowOrder.ua_nonneg,
  `Goldbach.Analytic.LowOrder.arc_norm_facts,
  `Goldbach.Analytic.LowOrder.Hstar_nonneg,
  `Goldbach.Analytic.LowOrder.Fbar,
  `Goldbach.Analytic.LowOrder.eq_one_of_le_two,
  `Goldbach.Analytic.LowOrder.norm_Fchi_le,
  `Goldbach.Analytic.LowOrder.E_arc_decomp,
  `Goldbach.Analytic.LowOrder.lemma71,
  `Goldbach.Analytic.LowOrder.Splus_eq_sN,
  `Goldbach.Analytic.LowOrder.S3_lower,
  `Goldbach.Analytic.LowOrder.kapm_pos,
  `Goldbach.Analytic.LowOrder.kapm_le_kap,
  `Goldbach.Analytic.LowOrder.ua_le_cbar_div_t,
  `Goldbach.Analytic.LowOrder.main_term_eq,
  `Goldbach.Analytic.LowOrder.supE_witness,
  `Goldbach.Analytic.LowOrder.supE_le_Splus,
  `Goldbach.Analytic.LowOrder.supE_le_Splus_circle,
  `Goldbach.Analytic.LowOrder.supE_le_sN,
  `Goldbach.Analytic.sum_norm_tau_sq,
  `Goldbach.Analytic.sum_inv_mul_char_eq,
  `Goldbach.Analytic.inv_apply_neg_one]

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
  `Goldbach.Analytic.Farey.Fset,
  `Goldbach.Analytic.Farey.mem_Fset,
  `Goldbach.Analytic.Farey.zero_mem,
  `Goldbach.Analytic.Farey.one_mem,
  `Goldbach.Analytic.Farey.succ,
  `Goldbach.Analytic.Farey.pred,
  `Goldbach.Analytic.Farey.succ_spec,
  `Goldbach.Analytic.Farey.pred_spec,
  `Goldbach.Analytic.Farey.Cons,
  `Goldbach.Analytic.Farey.cons_succ,
  `Goldbach.Analytic.Farey.cons_pred,
  `Goldbach.Analytic.Farey.Cons.lt_one,
  `Goldbach.Analytic.Farey.Cons.pos,
  `Goldbach.Analytic.Farey.Cons.succ_eq,
  `Goldbach.Analytic.Farey.Cons.pred_eq,
  `Goldbach.Analytic.Farey.consecutive,
  `Goldbach.Analytic.Farey.consecutive_det,
  `Goldbach.Analytic.Farey.consecutive_den_add,
  `Goldbach.Analytic.Farey.den_pred_one,
  `Goldbach.Analytic.Farey.cons_den_add_lt,
  `Goldbach.Analytic.Farey.Fpt,
  `Goldbach.Analytic.Farey.mem_Fpt,
  `Goldbach.Analytic.Farey.qplus,
  `Goldbach.Analytic.Farey.qminus,
  `Goldbach.Analytic.Farey.lo,
  `Goldbach.Analytic.Farey.hi,
  `Goldbach.Analytic.Farey.arc,
  `Goldbach.Analytic.Farey.delta,
  `Goldbach.Analytic.Farey.core,
  `Goldbach.Analytic.Farey.den_pos_real,
  `Goldbach.Analytic.Farey.hi_pos,
  `Goldbach.Analytic.Farey.lo_neg,
  `Goldbach.Analytic.Farey.cons_mid,
  `Goldbach.Analytic.Farey.lo_eq_hi_pred,
  `Goldbach.Analytic.Farey.hi_pred_one,
  `Goldbach.Analytic.Farey.hi_lt_succ,
  `Goldbach.Analytic.Farey.arc_in_domain,
  `Goldbach.Analytic.Farey.arc_sep,
  `Goldbach.Analytic.Farey.arc_exists,
  `Goldbach.Analytic.Farey.arc_unique_k,
  `Goldbach.Analytic.Farey.arc_unique,
  `Goldbach.Analytic.Farey.den_add_qminus,
  `Goldbach.Analytic.Farey.den_add_qplus,
  `Goldbach.Analytic.Farey.arc_beta_le,
  `Goldbach.Analytic.Farey.core_lt_arc,
  `Goldbach.Analytic.Farey.core_subset_arc,
  `Goldbach.Analytic.Farey.core_disjoint,
  `Goldbach.Analytic.Farey.gap_beta,
  `Goldbach.Analytic.Farey.Yb,
  `Goldbach.Analytic.Farey.cb,
  `Goldbach.Analytic.Farey.Mfun,
  `Goldbach.Analytic.Farey.Yb_re,
  `Goldbach.Analytic.Farey.Yb_im,
  `Goldbach.Analytic.Farey.nu_le_norm_Yb,
  `Goldbach.Analytic.Farey.beta_le_norm_Yb,
  `Goldbach.Analytic.Farey.Yb_ne_zero,
  `Goldbach.Analytic.Farey.delta_le_quarter,
  `Goldbach.Analytic.Farey.round_eq_zero_of,
  `Goldbach.Analytic.Farey.cb_rep,
  `Goldbach.Analytic.Farey.cb_of_rep,
  `Goldbach.Analytic.Farey.cb_add_one,
  `Goldbach.Analytic.Farey.mem_core_iff,
  `Goldbach.Analytic.Farey.Mfun_core,
  `Goldbach.Analytic.Farey.Mfun_gap,
  `Goldbach.Analytic.Farey.Mfun_eq_zero,
  `Goldbach.Analytic.Farey.measurable_Mfun,
  `Goldbach.Analytic.Farey.norm_Mfun_le,
  `Goldbach.Analytic.Farey.Mfun_periodic,
  `Goldbach.Analytic.LowOrder.fGen_periodic,
  `Goldbach.Analytic.LowOrder.summable_fGen,
  `Goldbach.Analytic.LowOrder.norm_fGen_term,
  `Goldbach.Analytic.LowOrder.fGen_tendstoUniformly,
  `Goldbach.Analytic.LowOrder.Efun,
  `Goldbach.Analytic.LowOrder.Efun_periodic,
  `Goldbach.Analytic.LowOrder.EonT,
  `Goldbach.Analytic.LowOrder.EonT_coe,
  `Goldbach.Analytic.LowOrder.uOf,
  `Goldbach.Analytic.LowOrder.uOf_nonneg,
  `Goldbach.Analytic.LowOrder.nu_mul,
  `Goldbach.Analytic.LowOrder.norm_Yb,
  `Goldbach.Analytic.LowOrder.abs_arg_Yb,
  `Goldbach.Analytic.LowOrder.norm_Yb_rpow,
  `Goldbach.Analytic.LowOrder.uOf_le_ua,
  `Goldbach.Analytic.LowOrder.ua_nonneg,
  `Goldbach.Analytic.LowOrder.arc_norm_facts,
  `Goldbach.Analytic.LowOrder.Hstar_nonneg,
  `Goldbach.Analytic.LowOrder.Fbar,
  `Goldbach.Analytic.LowOrder.eq_one_of_le_two,
  `Goldbach.Analytic.LowOrder.norm_Fchi_le,
  `Goldbach.Analytic.LowOrder.E_arc_decomp,
  `Goldbach.Analytic.LowOrder.lemma71,
  `Goldbach.Analytic.LowOrder.Splus_eq_sN,
  `Goldbach.Analytic.LowOrder.S3_lower,
  `Goldbach.Analytic.LowOrder.kapm_pos,
  `Goldbach.Analytic.LowOrder.kapm_le_kap,
  `Goldbach.Analytic.LowOrder.ua_le_cbar_div_t,
  `Goldbach.Analytic.LowOrder.main_term_eq,
  `Goldbach.Analytic.LowOrder.supE_witness,
  `Goldbach.Analytic.LowOrder.supE_le_Splus,
  `Goldbach.Analytic.LowOrder.supE_le_Splus_circle,
  `Goldbach.Analytic.LowOrder.supE_le_sN,
  `Goldbach.Analytic.sum_norm_tau_sq,
  `Goldbach.Analytic.sum_inv_mul_char_eq,
  `Goldbach.Analytic.inv_apply_neg_one]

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

end Goldbach.CheckM5d

-- Goldbach/Analytic/Farey.lean: 48
#print axioms Goldbach.Analytic.Farey.Fset
#print axioms Goldbach.Analytic.Farey.mem_Fset
#print axioms Goldbach.Analytic.Farey.zero_mem
#print axioms Goldbach.Analytic.Farey.one_mem
#print axioms Goldbach.Analytic.Farey.succ
#print axioms Goldbach.Analytic.Farey.pred
#print axioms Goldbach.Analytic.Farey.succ_spec
#print axioms Goldbach.Analytic.Farey.pred_spec
#print axioms Goldbach.Analytic.Farey.Cons
#print axioms Goldbach.Analytic.Farey.cons_succ
#print axioms Goldbach.Analytic.Farey.cons_pred
#print axioms Goldbach.Analytic.Farey.Cons.lt_one
#print axioms Goldbach.Analytic.Farey.Cons.pos
#print axioms Goldbach.Analytic.Farey.Cons.succ_eq
#print axioms Goldbach.Analytic.Farey.Cons.pred_eq
#print axioms Goldbach.Analytic.Farey.consecutive
#print axioms Goldbach.Analytic.Farey.consecutive_det
#print axioms Goldbach.Analytic.Farey.consecutive_den_add
#print axioms Goldbach.Analytic.Farey.den_pred_one
#print axioms Goldbach.Analytic.Farey.cons_den_add_lt
#print axioms Goldbach.Analytic.Farey.Fpt
#print axioms Goldbach.Analytic.Farey.mem_Fpt
#print axioms Goldbach.Analytic.Farey.qplus
#print axioms Goldbach.Analytic.Farey.qminus
#print axioms Goldbach.Analytic.Farey.lo
#print axioms Goldbach.Analytic.Farey.hi
#print axioms Goldbach.Analytic.Farey.arc
#print axioms Goldbach.Analytic.Farey.delta
#print axioms Goldbach.Analytic.Farey.core
#print axioms Goldbach.Analytic.Farey.den_pos_real
#print axioms Goldbach.Analytic.Farey.hi_pos
#print axioms Goldbach.Analytic.Farey.lo_neg
#print axioms Goldbach.Analytic.Farey.cons_mid
#print axioms Goldbach.Analytic.Farey.lo_eq_hi_pred
#print axioms Goldbach.Analytic.Farey.hi_pred_one
#print axioms Goldbach.Analytic.Farey.hi_lt_succ
#print axioms Goldbach.Analytic.Farey.arc_in_domain
#print axioms Goldbach.Analytic.Farey.arc_sep
#print axioms Goldbach.Analytic.Farey.arc_exists
#print axioms Goldbach.Analytic.Farey.arc_unique_k
#print axioms Goldbach.Analytic.Farey.arc_unique
#print axioms Goldbach.Analytic.Farey.den_add_qminus
#print axioms Goldbach.Analytic.Farey.den_add_qplus
#print axioms Goldbach.Analytic.Farey.arc_beta_le
#print axioms Goldbach.Analytic.Farey.core_lt_arc
#print axioms Goldbach.Analytic.Farey.core_subset_arc
#print axioms Goldbach.Analytic.Farey.core_disjoint
#print axioms Goldbach.Analytic.Farey.gap_beta
-- Goldbach/Analytic/MajorArcs.lean: 28
#print axioms Goldbach.Analytic.Farey.Yb
#print axioms Goldbach.Analytic.Farey.cb
#print axioms Goldbach.Analytic.Farey.Mfun
#print axioms Goldbach.Analytic.Farey.Yb_re
#print axioms Goldbach.Analytic.Farey.Yb_im
#print axioms Goldbach.Analytic.Farey.nu_le_norm_Yb
#print axioms Goldbach.Analytic.Farey.beta_le_norm_Yb
#print axioms Goldbach.Analytic.Farey.Yb_ne_zero
#print axioms Goldbach.Analytic.Farey.delta_le_quarter
#print axioms Goldbach.Analytic.Farey.round_eq_zero_of
#print axioms Goldbach.Analytic.Farey.cb_rep
#print axioms Goldbach.Analytic.Farey.cb_of_rep
#print axioms Goldbach.Analytic.Farey.cb_add_one
#print axioms Goldbach.Analytic.Farey.mem_core_iff
#print axioms Goldbach.Analytic.Farey.Mfun_core
#print axioms Goldbach.Analytic.Farey.Mfun_gap
#print axioms Goldbach.Analytic.Farey.Mfun_eq_zero
#print axioms Goldbach.Analytic.Farey.measurable_Mfun
#print axioms Goldbach.Analytic.Farey.norm_Mfun_le
#print axioms Goldbach.Analytic.Farey.Mfun_periodic
#print axioms Goldbach.Analytic.LowOrder.fGen_periodic
#print axioms Goldbach.Analytic.LowOrder.summable_fGen
#print axioms Goldbach.Analytic.LowOrder.norm_fGen_term
#print axioms Goldbach.Analytic.LowOrder.fGen_tendstoUniformly
#print axioms Goldbach.Analytic.LowOrder.Efun
#print axioms Goldbach.Analytic.LowOrder.Efun_periodic
#print axioms Goldbach.Analytic.LowOrder.EonT
#print axioms Goldbach.Analytic.LowOrder.EonT_coe
-- Goldbach/Analytic/ArcBound.lean: 25
#print axioms Goldbach.Analytic.LowOrder.uOf
#print axioms Goldbach.Analytic.LowOrder.uOf_nonneg
#print axioms Goldbach.Analytic.LowOrder.nu_mul
#print axioms Goldbach.Analytic.LowOrder.norm_Yb
#print axioms Goldbach.Analytic.LowOrder.abs_arg_Yb
#print axioms Goldbach.Analytic.LowOrder.norm_Yb_rpow
#print axioms Goldbach.Analytic.LowOrder.uOf_le_ua
#print axioms Goldbach.Analytic.LowOrder.ua_nonneg
#print axioms Goldbach.Analytic.LowOrder.arc_norm_facts
#print axioms Goldbach.Analytic.LowOrder.Hstar_nonneg
#print axioms Goldbach.Analytic.LowOrder.Fbar
#print axioms Goldbach.Analytic.LowOrder.eq_one_of_le_two
#print axioms Goldbach.Analytic.LowOrder.norm_Fchi_le
#print axioms Goldbach.Analytic.LowOrder.E_arc_decomp
#print axioms Goldbach.Analytic.LowOrder.lemma71
#print axioms Goldbach.Analytic.LowOrder.Splus_eq_sN
#print axioms Goldbach.Analytic.LowOrder.S3_lower
#print axioms Goldbach.Analytic.LowOrder.kapm_pos
#print axioms Goldbach.Analytic.LowOrder.kapm_le_kap
#print axioms Goldbach.Analytic.LowOrder.ua_le_cbar_div_t
#print axioms Goldbach.Analytic.LowOrder.main_term_eq
#print axioms Goldbach.Analytic.LowOrder.supE_witness
#print axioms Goldbach.Analytic.LowOrder.supE_le_Splus
#print axioms Goldbach.Analytic.LowOrder.supE_le_Splus_circle
#print axioms Goldbach.Analytic.LowOrder.supE_le_sN
-- Goldbach/Analytic/GaussOrth.lean: 3
#print axioms Goldbach.Analytic.sum_norm_tau_sq
#print axioms Goldbach.Analytic.sum_inv_mul_char_eq
#print axioms Goldbach.Analytic.inv_apply_neg_one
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
