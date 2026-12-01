/-
Faz 5 D1_used round (definitions.md Sürüm 1.4): `#print axioms` for every declaration of the Lean files changed
in this round (each once) and regressions; meta checks HYPCHECK / BRIDGE_TYPE / BINDERS (see
code/scripts/faz5_D1used_axioms_gen.py). Generated; do not edit by hand.
-/
import Goldbach.Elementary.Chebyshev
import Goldbach.Analytic.M3bExtra
import Goldbach.Analytic.LeftEdgeExtra
import Goldbach.Analytic.L11
import Goldbach.TheoremA

open Lean Elab Command

namespace Goldbach.D1UsedCheck

/-- The final codomain of a type is `Prop`. -/
partial def isPropValued : Expr → Bool
  | .forallE _ _ b _ => isPropValued b
  | .mdata _ e => isPropValued e
  | .sort .zero => true
  | _ => false

/-- The binder types of a ∀-telescope (loose bound variables are irrelevant: only constants are read). -/
partial def binderTypes : Expr → List Expr
  | .forallE _ t b _ => t :: binderTypes b
  | .mdata _ e => binderTypes e
  | _ => []

/-- Transitive closure through definitions whose type ends in `Prop`. -/
partial def closure (env : Environment) : List Name → NameSet → NameSet
  | [], vis => vis
  | c :: cs, vis =>
    if vis.contains c then closure env cs vis else
    let vis := vis.insert c
    match env.find? c with
    | some (.defnInfo d) =>
      if isPropValued d.type then closure env (d.value.getUsedConstants.toList ++ cs) vis
      else closure env cs vis
    | _ => closure env cs vis

/-- Constants of the hypothesis binder types: binders of the type (theorems), of the value (`def … : Prop`). -/
def hypConsts (ci : ConstantInfo) : List Name :=
  let e := match ci with
    | .defnInfo d => if d.type.isProp then d.value else d.type
    | c => c.type
  (binderTypes e).foldl (fun acc t => acc ++ t.getUsedConstants.toList) []

/-- The type is literally `Goldbach.D1_BMOR → Goldbach.D1_used`. -/
def isBridgeType : Expr → Bool
  | .forallE _ (.const a []) (.const b []) _ => a == `Goldbach.D1_BMOR && b == `Goldbach.D1_used
  | _ => false

def checkNames : List Name := [
  `Goldbach.Elementary.PropKstar_analytic,
  `Goldbach.Elementary.PropKstar_sharp,
  `Goldbach.Elementary.propKstar_of_sharp,
  `Goldbach.Elementary.theoremA_of_propKstar,
  `Goldbach.Elementary.corollaryC_of_propKstar,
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
  `Goldbach.D1_BMOR_imp_D1_used,
  `Goldbach.Analytic.summable_Zchi,
  `Goldbach.TheoremA_final]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in checkNames do
    match env.find? n with
    | none => logInfo m!"HYPCHECK {n} found=false bmor=false used=false"
    | some ci =>
      let cl := closure env (hypConsts ci) {}
      logInfo m!"HYPCHECK {n} found=true bmor={cl.contains `Goldbach.D1_BMOR} used={cl.contains `Goldbach.D1_used}"
  match env.find? `Goldbach.D1_BMOR_imp_D1_used with
  | some ci => logInfo m!"BRIDGE_TYPE ok={isBridgeType ci.type}"
  | none => logInfo m!"BRIDGE_TYPE ok=false"
  match env.find? `Goldbach.Cert.Sharp.C_le_C_A with
  | some ci => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n={(binderTypes ci.type).length}"
  | none => logInfo m!"BINDERS Goldbach.Cert.Sharp.C_le_C_A n=missing"

end Goldbach.D1UsedCheck

-- Goldbach/Hypotheses.lean: 11
#print axioms Goldbach.bmorZeroSet
#print axioms Goldbach.zeroCountL
#print axioms Goldbach.bwZeroSet
#print axioms Goldbach.zeroCountZeta
#print axioms Goldbach.bmorEll
#print axioms Goldbach.D1_BMOR
#print axioms Goldbach.D1_used
#print axioms Goldbach.D1_BMOR_imp_D1_used
-- (Lean round 1.4a: `Goldbach.instCoeD1BMORD1used` removed, critic 0140 (d); its line of the faz5_D1used record stays in results/faz5_D1used/20261127-235442/print_axioms.txt)
#print axioms Goldbach.D2_BW
#print axioms Goldbach.BinaryGoldbachUpTo
-- Goldbach/Cert/BoxN0.lean: 28
#print axioms Goldbach.Cert.Box.ellD1
#print axioms Goldbach.Cert.Box.MD1
#print axioms Goldbach.Cert.Box.ED1
#print axioms Goldbach.Cert.Box.PD1
#print axioms Goldbach.Cert.Box.NplusD1
#print axioms Goldbach.Cert.Box.BZ
#print axioms Goldbach.Cert.Box.NplusZeta
#print axioms Goldbach.Cert.Box.n0D1
#print axioms Goldbach.Cert.Box.n0Zeta
#print axioms Goldbach.Cert.Box.e_gt_27
#print axioms Goldbach.Cert.Box.e_lt_28
#print axioms Goldbach.Cert.Box.log_six_ge
#print axioms Goldbach.Cert.Box.log_two_pi_ge_crude
#print axioms Goldbach.Cert.Box.log_four_le
#print axioms Goldbach.Cert.Box.one_div_pi_le
#print axioms Goldbach.Cert.Box.one_div_pi_ge
#print axioms Goldbach.Cert.Box.log_c5_le
#print axioms Goldbach.Cert.Box.log_c19_le
#print axioms Goldbach.Cert.Box.log_k_le
#print axioms Goldbach.Cert.Box.ellD1_pos
#print axioms Goldbach.Cert.Box.PD1_five_sevenths_le
#print axioms Goldbach.Cert.Box.PD1_ge_le
#print axioms Goldbach.Cert.Box.G_D1
#print axioms Goldbach.Cert.Box.log_two_pi_ge
#print axioms Goldbach.Cert.Box.BZ_e
#print axioms Goldbach.Cert.Box.two_BZ_e_le
#print axioms Goldbach.Cert.Box.two_BZ_le
#print axioms Goldbach.Cert.Box.G_zeta
-- Goldbach/Cert/Close2d.lean: 9
#print axioms Goldbach.Cert.Box.kapU_eq
#print axioms Goldbach.Cert.Box.lamU_eq
#print axioms Goldbach.Cert.Box.NstarU_eq
#print axioms Goldbach.Cert.Box.kapmU_eq
#print axioms Goldbach.Cert.Box.cbarU_eq
#print axioms Goldbach.Cert.Box.sklU_eq
#print axioms Goldbach.Cert.Estar.Ifin_n0D1
#print axioms Goldbach.Cert.Estar.Ifin_n0z
#print axioms Goldbach.Cert.Estar.propKstar_numeric_full
-- Goldbach/Analytic/WindowCount.lean: 41
#print axioms Goldbach.Analytic.zeroWindow
#print axioms Goldbach.Analytic.windowCount
#print axioms Goldbach.Analytic.distZero
#print axioms Goldbach.Analytic.distZero_nonneg
#print axioms Goldbach.Analytic.distZero_eq_infDist
#print axioms Goldbach.Analytic.abs_le_distZero_add
#print axioms Goldbach.Analytic.distZero_le_abs
#print axioms Goldbach.Analytic.finsum_mem_le_of_subset
#print axioms Goldbach.Analytic.finsum_mem_add_le
#print axioms Goldbach.Analytic.windowCount_le_zeroCountL
#print axioms Goldbach.Analytic.zeroCountL_add_windowCount_le
#print axioms Goldbach.Analytic.windowCount_modOne
#print axioms Goldbach.Analytic.zeroCountZeta_add_windowCount_le
#print axioms Goldbach.Analytic.windowCount_modOne_neg
#print axioms Goldbach.Analytic.Mq
#print axioms Goldbach.Analytic.Ecal
#print axioms Goldbach.Analytic.Mz
#print axioms Goldbach.Analytic.R2
#print axioms Goldbach.Analytic.SW
#print axioms Goldbach.Analytic.B0
#print axioms Goldbach.Analytic.KD1
#print axioms Goldbach.Analytic.KZ
#print axioms Goldbach.Analytic.cW
#print axioms Goldbach.Analytic.xlog_diff
#print axioms Goldbach.Analytic.log_div_two_pi_e
#print axioms Goldbach.Analytic.Mq_diff
#print axioms Goldbach.Analytic.Mz_diff
#print axioms Goldbach.Analytic.Ecal_le
#print axioms Goldbach.Analytic.Ecal_add_quarter_le
#print axioms Goldbach.Analytic.one_le_log_add_eight
#print axioms Goldbach.Analytic.R2_le
#print axioms Goldbach.Analytic.D1_two_sided
#print axioms Goldbach.Analytic.D1_upper
#print axioms Goldbach.Analytic.D2_two_sided
#print axioms Goldbach.Analytic.cW_nonneg
#print axioms Goldbach.Analytic.le_cW_log
#print axioms Goldbach.Analytic.lemmaW3_gt_one
#print axioms Goldbach.Analytic.lemmaW3_one_pos
#print axioms Goldbach.Analytic.distZero_neg
#print axioms Goldbach.Analytic.lemmaW3_one
#print axioms Goldbach.Analytic.lemmaW3
-- Goldbach/Analytic/ZeroMajorants.lean: 29
#print axioms Goldbach.Analytic.zeroCountL_mono
#print axioms Goldbach.Analytic.zeroCountZeta_mono
#print axioms Goldbach.Analytic.not_isPrimitive_two
#print axioms Goldbach.Analytic.three_le_of_isPrimitive
#print axioms Goldbach.Analytic.zeroCountL_le_NplusD1_branch
#print axioms Goldbach.Analytic.zeroCountL_le_NplusD1
#print axioms Goldbach.Analytic.BZ_eq_Mz_add_R2
#print axioms Goldbach.Analytic.zeroCountZeta_le_max_BZ
#print axioms Goldbach.Analytic.zeroCountZeta_le_NplusZeta
#print axioms Goldbach.Analytic.zeroCountL_one_le
#print axioms Goldbach.Analytic.NplusD1_nonneg
#print axioms Goldbach.Analytic.ED1_mono
#print axioms Goldbach.Analytic.ellD1_mono
#print axioms Goldbach.Analytic.PD1_mono
#print axioms Goldbach.Analytic.NplusD1_branch_mono
#print axioms Goldbach.Analytic.NplusD1_mono_q
#print axioms Goldbach.Analytic.zeroCountL_le_growth
#print axioms Goldbach.Analytic.two_zeroCountZeta_le_growth
#print axioms Goldbach.Analytic.zeroCountL_one_le_growth
#print axioms Goldbach.Analytic.rD1
#print axioms Goldbach.Analytic.rZeta
#print axioms Goldbach.Analytic.pointwise_iff
#print axioms Goldbach.Analytic.one_le_log_q_t_e
#print axioms Goldbach.Analytic.GD1_iff
#print axioms Goldbach.Analytic.Gzeta_iff
#print axioms Goldbach.Analytic.rD1_le_n0D1
#print axioms Goldbach.Analytic.rZeta_le_n0Zeta
#print axioms Goldbach.Analytic.n0Zeta_lower
#print axioms Goldbach.Analytic.n0D1_lower
-- Goldbach/Analytic/ZeroSums.lean: 66
#print axioms Goldbach.Analytic.wTh
#print axioms Goldbach.Analytic.WTh
#print axioms Goldbach.Analytic.cosh_pi_neg
#print axioms Goldbach.Analytic.WTh_eq_avg
#print axioms Goldbach.Analytic.wTh_neg
#print axioms Goldbach.Analytic.WTh_neg_theta
#print axioms Goldbach.Analytic.WTh_neg_t
#print axioms Goldbach.Analytic.WTh_abs
#print axioms Goldbach.Analytic.wTh_nonneg
#print axioms Goldbach.Analytic.WTh_nonneg
#print axioms Goldbach.Analytic.WTh_zero
#print axioms Goldbach.Analytic.wTh_zero_eq_WTh_zero
#print axioms Goldbach.Analytic.dWTh
#print axioms Goldbach.Analytic.mWp
#print axioms Goldbach.Analytic.hasDerivAt_WTh
#print axioms Goldbach.Analytic.bracket_le
#print axioms Goldbach.Analytic.dWTh_eq
#print axioms Goldbach.Analytic.dWTh_neg
#print axioms Goldbach.Analytic.mWp_nonneg
#print axioms Goldbach.Analytic.WTh_strictAntiOn
#print axioms Goldbach.Analytic.cosh_le_exp_abs
#print axioms Goldbach.Analytic.WTh_le_exp
#print axioms Goldbach.Analytic.tendsto_WTh
#print axioms Goldbach.Analytic.mWp_le
#print axioms Goldbach.Analytic.integral_mWp
#print axioms Goldbach.Analytic.measurable_mWp
#print axioms Goldbach.Analytic.mWp_le_exp
#print axioms Goldbach.Analytic.zeroMult
#print axioms Goldbach.Analytic.zeroMult_nonneg
#print axioms Goldbach.Analytic.achi
#print axioms Goldbach.Analytic.Zchi
#print axioms Goldbach.Analytic.Zchi_neg
#print axioms Goldbach.Analytic.norm_zeroTerm_eq_mult
#print axioms Goldbach.Analytic.norm_zeroSum_le
#print axioms Goldbach.Analytic.Zchi0_eq_Zchi
#print axioms Goldbach.Analytic.sum_mult_lt_le_zeroCountL
#print axioms Goldbach.Analytic.stieltjes_finset_le
#print axioms Goldbach.Analytic.sum_Zchi_le_of_count
#print axioms Goldbach.Analytic.Zchi_le_of_count
#print axioms Goldbach.Analytic.measurable_NplusD1
#print axioms Goldbach.Analytic.NplusD1_le_quad
#print axioms Goldbach.Analytic.integrableOn_mWp_mul
#print axioms Goldbach.Analytic.integrableOn_mWp_NplusD1
#print axioms Goldbach.Analytic.integrableOn_mWp_NplusZeta
#print axioms Goldbach.Analytic.ZplusD1
#print axioms Goldbach.Analytic.Zplusq
#print axioms Goldbach.Analytic.ZplusZeta
#print axioms Goldbach.Analytic.Zhat
#print axioms Goldbach.Analytic.ZplusD1_nonneg
#print axioms Goldbach.Analytic.Zplusq_nonneg
#print axioms Goldbach.Analytic.mWp_zero_eq
#print axioms Goldbach.Analytic.ZplusZeta_zero_eq_z0
#print axioms Goldbach.Analytic.Zchi_le_Zplusq
#print axioms Goldbach.Analytic.Zchi_one_le_ZplusZeta
#print axioms Goldbach.Analytic.Zplusq_mono
#print axioms Goldbach.Analytic.Zhat_mono
#print axioms Goldbach.Analytic.Zchi_le_Zhat
#print axioms Goldbach.Analytic.norm_R0_one_le_Zhat
#print axioms Goldbach.Analytic.integrableOn_Jcal_integrand_real
#print axioms Goldbach.Analytic.Jcal_mono_real
#print axioms Goldbach.Analytic.Rcal
#print axioms Goldbach.Analytic.Rcal_mono
#print axioms Goldbach.Analytic.norm_R0_one_le_Rcal
#print axioms Goldbach.Analytic.norm_R0_le_Rcal
#print axioms Goldbach.Analytic.norm_R0_one_le_R1
#print axioms Goldbach.Analytic.norm_R0_le_Zhat
-- Goldbach/Analytic/CertBridges.lean: 14
#print axioms Goldbach.Analytic.ce_eq_c_e
#print axioms Goldbach.Analytic.max_one_ce_eq_f1
#print axioms Goldbach.Analytic.Jcal_one_zero
#print axioms Goldbach.Analytic.Jcal_natOne_zero
#print axioms Goldbach.Analytic.Jcal_one_zero_Ifin
#print axioms Goldbach.Analytic.cL11_nonneg
#print axioms Goldbach.Analytic.L11Hyp
#print axioms Goldbach.Analytic.L11_statement
#print axioms Goldbach.Analytic.L11Hyp.apply
#print axioms Goldbach.Analytic.explicit_formula_of_L11_statement
#print axioms Goldbach.Analytic.R0_one_eq_of_L11_statement
#print axioms Goldbach.Analytic.norm_R0_one_le_cert
#print axioms Goldbach.Analytic.norm_R0_one_le_cert_q1
#print axioms Goldbach.Analytic.Jcal_cL11_props
-- Goldbach/Analytic/ExplicitFormula.lean: 15
#print axioms Goldbach.Analytic.zeroRect
#print axioms Goldbach.Analytic.zeroRect_finite
#print axioms Goldbach.Analytic.zC
#print axioms Goldbach.Analytic.wC
#print axioms Goldbach.Analytic.resF
#print axioms Goldbach.Analytic.rect_identity
#print axioms Goldbach.Analytic.norm_cpow_neg_le
#print axioms Goldbach.Analytic.norm_explicitIntegrand_le
#print axioms Goldbach.Analytic.norm_horizontal_edge_le
#print axioms Goldbach.Analytic.tendsto_cube_mul_exp_neg
#print axioms Goldbach.Analytic.tendsto_horizontal_bound
#print axioms Goldbach.Analytic.zeroTerm
#print axioms Goldbach.Analytic.zeroTerm_eq_zero_of_ne
#print axioms Goldbach.Analytic.tendsto_zeroSum
#print axioms Goldbach.Analytic.explicit_formula_of_inputs
-- Goldbach/Analytic/ExplicitFormulaGRH.lean: 9
#print axioms Goldbach.Analytic.norm_Gamma_half_le
#print axioms Goldbach.Analytic.re_eq_half_of_GRH
#print axioms Goldbach.Analytic.norm_zeroTerm_eq
#print axioms Goldbach.Analytic.norm_Gamma_cpow_half_le
#print axioms Goldbach.Analytic.norm_zeroTerm_le
#print axioms Goldbach.Analytic.sum_mult_le_windowCount
#print axioms Goldbach.Analytic.summable_zeroTerm
#print axioms Goldbach.Analytic.explicit_formula
#print axioms Goldbach.Analytic.R0_one_eq
-- Goldbach/Analytic/GoodHeights.lean: 29
#print axioms Goldbach.Analytic.MGam
#print axioms Goldbach.Analytic.Gamma_le_MGam
#print axioms Goldbach.Analytic.MGam_pos
#print axioms Goldbach.Analytic.norm_Gamma_le_Gamma_re
#print axioms Goldbach.Analytic.norm_Gamma_le_MGam
#print axioms Goldbach.Analytic.norm_sin_le_exp
#print axioms Goldbach.Analytic.norm_Gamma_ge
#print axioms Goldbach.Analytic.norm_Gammaℝ_le
#print axioms Goldbach.Analytic.norm_Gammaℝ_ge
#print axioms Goldbach.Analytic.Cchi
#print axioms Goldbach.Analytic.one_le_Cchi
#print axioms Goldbach.Analytic.norm_gammaFactor_le
#print axioms Goldbach.Analytic.norm_gammaFactor_ge
#print axioms Goldbach.Analytic.norm_LFunction_growth
#print axioms Goldbach.Analytic.Mnat
#print axioms Goldbach.Analytic.Mnat_nonneg
#print axioms Goldbach.Analytic.Mnat_mono
#print axioms Goldbach.Analytic.exp_Mnat
#print axioms Goldbach.Analytic.landau_step
#print axioms Goldbach.Analytic.exists_far_point
#print axioms Goldbach.Analytic.finsum_mem_union_le
#print axioms Goldbach.Analytic.signedWindow
#print axioms Goldbach.Analytic.signedWindow_finite
#print axioms Goldbach.Analytic.signedWindow_count_le
#print axioms Goldbach.Analytic.bigWindow_count_le
#print axioms Goldbach.Analytic.log_sq_le
#print axioms Goldbach.Analytic.Aprime
#print axioms Goldbach.Analytic.lemmaHprime_sign
#print axioms Goldbach.Analytic.lemmaHprime
-- Goldbach/Analytic/LeftEdge.lean: 19
#print axioms Goldbach.Analytic.Jcal
#print axioms Goldbach.Analytic.Jfun
#print axioms Goldbach.Analytic.explicitIntegrand_left
#print axioms Goldbach.Analytic.norm_Gamma_neg_half_eq
#print axioms Goldbach.Analytic.norm_cpow_left
#print axioms Goldbach.Analytic.gL
#print axioms Goldbach.Analytic.gL_abs
#print axioms Goldbach.Analytic.continuous_gL_abs
#print axioms Goldbach.Analytic.gL_bound
#print axioms Goldbach.Analytic.left_edge_of_L11
#print axioms Goldbach.Analytic.explicit_formula_of_L11
#print axioms Goldbach.Analytic.ce
#print axioms Goldbach.Analytic.summable_ce
#print axioms Goldbach.Analytic.ce_nonneg
#print axioms Goldbach.Analytic.norm_fchi_one_sub_le
#print axioms Goldbach.Analytic.Zchi0
#print axioms Goldbach.Analytic.norm_R0_one_le
#print axioms Goldbach.Analytic.norm_log_le
#print axioms Goldbach.Analytic.norm_R0_le
-- Goldbach/Analytic/LeftEdgeExtra.lean: 11
#print axioms Goldbach.Analytic.R0_one_eq_of_L11
#print axioms Goldbach.Analytic.JcalInt
#print axioms Goldbach.Analytic.Jcal_eq_JcalInt
#print axioms Goldbach.Analytic.integrable_gL_cosh
#print axioms Goldbach.Analytic.JcalInt_eq_gL
#print axioms Goldbach.Analytic.integrableOn_Jcal_integrand
#print axioms Goldbach.Analytic.integrableOn_Jcal_integrand'
#print axioms Goldbach.Analytic.log_q_pos
#print axioms Goldbach.Analytic.Jcal_nonneg
#print axioms Goldbach.Analytic.Jcal_mono_q
#print axioms Goldbach.Analytic.Jcal_mono_theta
-- Goldbach/Elementary/Chebyshev.lean: 26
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
#print axioms Goldbach.Elementary.theoremA_of_propKstar
#print axioms Goldbach.Elementary.corollaryC_of_propKstar
-- Regression / controls
#print axioms Goldbach.Cert.Sharp.C_le_C_A
#print axioms Goldbach.TheoremA_final
#print axioms Goldbach.CorollaryC_final
#print axioms Goldbach.C_A
#print axioms Goldbach.theoremA_final_iff
#print axioms Goldbach.corollaryC_of_theoremA
#print axioms Goldbach.Analytic.summable_Zchi
#print axioms Goldbach.Analytic.L11_statement_holds
#print axioms Goldbach.GRHHyp
