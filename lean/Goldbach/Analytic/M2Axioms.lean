/-
Faz 5 M2: `#print axioms` for every theorem and lemma of the M2 modules (ZeroSets, WindowCount,
GoodHeights); generated list, one line per declaration. Expected output for each:
`[propext, Classical.choice, Quot.sound]`.
-/
import Goldbach.Analytic.ZeroSets
import Goldbach.Analytic.WindowCount
import Goldbach.Analytic.GoodHeights

#print axioms Goldbach.Analytic.finite_closedBall_inter_zeros
#print axioms Goldbach.Analytic.norm_le_of_strip
#print axioms Goldbach.Analytic.bmorZeroSet_subset
#print axioms Goldbach.Analytic.bmorZeroSet_finite
#print axioms Goldbach.Analytic.bwZeroSet_finite
#print axioms Goldbach.Analytic.analyticOrderAt_ne_top_of_preconnected
#print axioms Goldbach.Analytic.analyticOnNhd_riemannZeta
#print axioms Goldbach.Analytic.analyticOrderAt_riemannZeta_ne_top
#print axioms Goldbach.Analytic.analyticOrderAt_LFunction_ne_top
#print axioms Goldbach.Analytic.one_le_analyticOrderNatAt
#print axioms Goldbach.Analytic.analyticAt_LFunction
#print axioms Goldbach.Analytic.mem_bmorZeroSet_order
#print axioms Goldbach.Analytic.mem_bwZeroSet_order
#print axioms Goldbach.Analytic.zeroCountL_eq_sum
#print axioms Goldbach.Analytic.zeroCountZeta_eq_sum
#print axioms Goldbach.Analytic.tendsto_conj_nhds
#print axioms Goldbach.Analytic.analyticAt_conj_conj
#print axioms Goldbach.Analytic.analyticOrderAt_conj_of_eq
#print axioms Goldbach.Analytic.analyticOrderAt_conj
#print axioms Goldbach.Analytic.analyticOrderNatAt_riemannZeta_conj
#print axioms Goldbach.Analytic.riemannZeta_ofReal_ne_zero
#print axioms Goldbach.Analytic.lemmaW2
#print axioms Goldbach.Analytic.lemmaW1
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
#print axioms Goldbach.Analytic.xlog_diff
#print axioms Goldbach.Analytic.log_div_two_pi_e
#print axioms Goldbach.Analytic.Mq_diff
#print axioms Goldbach.Analytic.Mz_diff
#print axioms Goldbach.Analytic.Ecal_le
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
#print axioms Goldbach.Analytic.Gamma_le_MGam
#print axioms Goldbach.Analytic.MGam_pos
#print axioms Goldbach.Analytic.norm_Gamma_le_Gamma_re
#print axioms Goldbach.Analytic.norm_Gamma_le_MGam
#print axioms Goldbach.Analytic.norm_sin_le_exp
#print axioms Goldbach.Analytic.norm_Gamma_ge
#print axioms Goldbach.Analytic.norm_Gammaℝ_le
#print axioms Goldbach.Analytic.norm_Gammaℝ_ge
#print axioms Goldbach.Analytic.one_le_Cchi
#print axioms Goldbach.Analytic.norm_gammaFactor_le
#print axioms Goldbach.Analytic.norm_gammaFactor_ge
#print axioms Goldbach.Analytic.norm_LFunction_growth
#print axioms Goldbach.Analytic.Mnat_nonneg
#print axioms Goldbach.Analytic.Mnat_mono
#print axioms Goldbach.Analytic.exp_Mnat
#print axioms Goldbach.Analytic.landau_step
#print axioms Goldbach.Analytic.exists_far_point
#print axioms Goldbach.Analytic.finsum_mem_union_le
#print axioms Goldbach.Analytic.signedWindow_finite
#print axioms Goldbach.Analytic.signedWindow_count_le
#print axioms Goldbach.Analytic.bigWindow_count_le
#print axioms Goldbach.Analytic.log_sq_le
#print axioms Goldbach.Analytic.lemmaHprime_sign
#print axioms Goldbach.Analytic.lemmaHprime
