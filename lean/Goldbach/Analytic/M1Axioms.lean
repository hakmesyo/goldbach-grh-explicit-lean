/-
Faz 5 M1: `#print axioms` for every theorem and lemma of the `Goldbach.Analytic` modules
(generated list; one line per declaration). Expected output for each: `[propext, Classical.choice,
Quot.sound]`.
-/
import Goldbach.Analytic.RectResidue
import Goldbach.Analytic.GammaDecay
import Goldbach.Analytic.Landau
import Goldbach.Analytic.LowerBoundL
import Goldbach.Analytic.Parseval
import Goldbach.Analytic.ZerosStrip
import Goldbach.Analytic.GammaParts
import Goldbach.Analytic.CahenMellin
import Goldbach.Analytic.AbelContinuation

#print axioms Goldbach.Analytic.integral_div_affine
#print axioms Goldbach.Analytic.log_sub_log_neg_of_im_pos
#print axioms Goldbach.Analytic.log_sub_log_neg_of_im_neg
#print axioms Goldbach.Analytic.rectIntegral_inv_sub
#print axioms Goldbach.Analytic.RectInt.of_continuousOn
#print axioms Goldbach.Analytic.rectIntegral_congr
#print axioms Goldbach.Analytic.rectIntegral_add
#print axioms Goldbach.Analytic.rectIntegral_const_mul
#print axioms Goldbach.Analytic.rectIntegral_finsetSum
#print axioms Goldbach.Analytic.edgesIn_closedRect_diff
#print axioms Goldbach.Analytic.continuousOn_inv_sub
#print axioms Goldbach.Analytic.rectIntegral_eq_of_decomp
#print axioms Goldbach.Analytic.eventually_nmem_finset_nhds
#print axioms Goldbach.Analytic.eventually_nmem_finset_punctured
#print axioms Goldbach.Analytic.rectIntegral_eq_of_simplePoles
#print axioms Goldbach.Analytic.InOpenRect.mem_closedRect
#print axioms Goldbach.Analytic.tendsto_sub_mul_logDeriv_aux
#print axioms Goldbach.Analytic.tendsto_sub_mul_logDeriv
#print axioms Goldbach.Analytic.rectIntegral_logDeriv
#print axioms Goldbach.Analytic.tendsto_horizontal_edge
#print axioms Goldbach.Analytic.integral_vertical_sub_eq
#print axioms Goldbach.Analytic.norm_rotIntegrand
#print axioms Goldbach.Analytic.integrableOn_rpow_exp
#print axioms Goldbach.Analytic.continuousAt_ofReal_cpow
#print axioms Goldbach.Analytic.continuousOn_rotIntegrand
#print axioms Goldbach.Analytic.integrableOn_rotIntegrand
#print axioms Goldbach.Analytic.differentiableOn_rotInt
#print axioms Goldbach.Analytic.cpow_neg_ofReal_eq
#print axioms Goldbach.Analytic.rotInt_eq
#print axioms Goldbach.Analytic.norm_Gamma_le
#print axioms Goldbach.Analytic.norm_Gamma_half_sq
#print axioms Goldbach.Analytic.Gamma_le_sqrt_pi
#print axioms Goldbach.Analytic.norm_Gamma_strip_pos
#print axioms Goldbach.Analytic.norm_Gamma_strip_upper
#print axioms Goldbach.Analytic.norm_Gamma_strip
#print axioms Goldbach.Analytic.norm_deriv_le_of_re_le
#print axioms Goldbach.Analytic.exists_log_of_ne_zero
#print axioms Goldbach.Analytic.deriv_eq_circleAverage_re
#print axioms Goldbach.Analytic.norm_deriv_le_of_re_le_sphere
#print axioms Goldbach.Analytic.differentiable_zeroPoly
#print axioms Goldbach.Analytic.zeroPoly_ne_zero
#print axioms Goldbach.Analytic.zeroPoly_split
#print axioms Goldbach.Analytic.eventually_nmem_finset_nhds'
#print axioms Goldbach.Analytic.eventually_nmem_finset_punctured'
#print axioms Goldbach.Analytic.exists_quotient_zeroPoly
#print axioms Goldbach.Analytic.logDeriv_div_zeroPoly
#print axioms Goldbach.Analytic.landau_L
#print axioms Goldbach.Analytic.analyticOrderNatAt_comp_add
#print axioms Goldbach.Analytic.landau_L_general
#print axioms Goldbach.Analytic.norm_LSeries_le_zeta_two
#print axioms Goldbach.Analytic.LFunction_norm_ge
#print axioms Goldbach.Analytic.integral_eAdd_int
#print axioms Goldbach.Analytic.integral_norm_sq_expSum
#print axioms Goldbach.Analytic.ne_one_of_isPrimitive
#print axioms Goldbach.Analytic.isPrimitive_inv
#print axioms Goldbach.Analytic.gammaFactor_ne_zero_of_re_pos
#print axioms Goldbach.Analytic.completed_eq_LFunction_mul
#print axioms Goldbach.Analytic.completedLFunction_ne_zero_of_re_nonpos
#print axioms Goldbach.Analytic.LFunction_eq_zero_iff_gammaFactor_of_re_nonpos
#print axioms Goldbach.Analytic.gammaFactor_ne_zero_of_im_ne_zero
#print axioms Goldbach.Analytic.gammaFactor_eq_zero_iff_of_strip
#print axioms Goldbach.Analytic.lemmaZ_1
#print axioms Goldbach.Analytic.lemmaZ_1_residue
#print axioms Goldbach.Analytic.lemmaZ_2_differentiableAt
#print axioms Goldbach.Analytic.lemmaZ_2_zeros
#print axioms Goldbach.Analytic.riemannZeta_zero_ne_zero
#print axioms Goldbach.Analytic.LFunction_eq_mul_of_even
#print axioms Goldbach.Analytic.lemmaZ_2_simple_zero
#print axioms Goldbach.Analytic.lemmaZ_3
#print axioms Goldbach.Analytic.lemmaZ_3_critical
#print axioms Goldbach.Analytic.lemmaZ_4_zero_mem
#print axioms Goldbach.Analytic.lemmaZ_4_differentiableAt
#print axioms Goldbach.Analytic.norm_Gamma_le_delta
#print axioms Goldbach.Analytic.norm_Gamma_neg_half_sq
#print axioms Goldbach.Analytic.inv_cosh_le
#print axioms Goldbach.Analytic.integrable_exp_neg_mul_abs
#print axioms Goldbach.Analytic.norm_Gamma_mul_cpow_le
#print axioms Goldbach.Analytic.cahen_mellin
#print axioms Goldbach.Analytic.norm_abelIntegrand_le
#print axioms Goldbach.Analytic.aestronglyMeasurable_abelIntegrand
#print axioms Goldbach.Analytic.integrableOn_abelIntegrand
#print axioms Goldbach.Analytic.norm_abelInt_le
#print axioms Goldbach.Analytic.differentiableOn_abelInt
#print axioms Goldbach.Analytic.sum_range_block
#print axioms Goldbach.Analytic.charPartialSum_mul_add
#print axioms Goldbach.Analytic.norm_charPartialSum_le
#print axioms Goldbach.Analytic.norm_charSum_Icc_le
#print axioms Goldbach.Analytic.measurable_charSumFloor
#print axioms Goldbach.Analytic.AS_a
#print axioms Goldbach.Analytic.differentiable_zetaResidueFun
#print axioms Goldbach.Analytic.norm_fractC_le
#print axioms Goldbach.Analytic.measurable_fractC
#print axioms Goldbach.Analytic.zeta_eq_abel_of_one_lt_re
#print axioms Goldbach.Analytic.AS_b
#print axioms Goldbach.Analytic.AS_c
#print axioms Goldbach.Analytic.AS_d
