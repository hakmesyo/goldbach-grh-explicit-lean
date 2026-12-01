/-
Faz 5 small Lean round (after M3 and const44 critics): `#print axioms` for every new or changed
declaration of this round (each once), plus regressions of the main chain.
Written by hand for results/faz5_small/ (list mirrored in the run's prereg.md).
-/
import Goldbach.Analytic.CertBridges
import Goldbach.Elementary.Chebyshev
import Goldbach.TheoremA

-- A1 (M3 T1): Lemma 5.9(2) conditional on L11, without `hleft`
#print axioms Goldbach.Analytic.R0_one_eq_of_L11
-- A2 (M3 T2): integrability / nonnegativity / monotonicity of 𝒥_q
#print axioms Goldbach.Analytic.Jcal_eq_JcalInt
#print axioms Goldbach.Analytic.integrable_gL_cosh
#print axioms Goldbach.Analytic.JcalInt_eq_gL
#print axioms Goldbach.Analytic.integrableOn_Jcal_integrand
#print axioms Goldbach.Analytic.integrableOn_Jcal_integrand'
#print axioms Goldbach.Analytic.log_q_pos
#print axioms Goldbach.Analytic.Jcal_nonneg
#print axioms Goldbach.Analytic.Jcal_mono_q
#print axioms Goldbach.Analytic.Jcal_mono_theta
-- A3 (M3 K2): bridges Analytic ↔ Cert
#print axioms Goldbach.Analytic.ce_eq_c_e
#print axioms Goldbach.Analytic.max_one_ce_eq_f1
#print axioms Goldbach.Analytic.Jcal_one_zero
#print axioms Goldbach.Analytic.Jcal_natOne_zero
#print axioms Goldbach.Analytic.Jcal_one_zero_Ifin
#print axioms Goldbach.Analytic.cL11_nonneg
#print axioms Goldbach.Analytic.L11Hyp.apply
#print axioms Goldbach.Analytic.explicit_formula_of_L11_statement
#print axioms Goldbach.Analytic.R0_one_eq_of_L11_statement
#print axioms Goldbach.Analytic.norm_R0_one_le_cert
#print axioms Goldbach.Analytic.norm_R0_one_le_cert_q1
#print axioms Goldbach.Analytic.Jcal_cL11_props
-- A4 (const44 T4): Sürüm 1.1 lemmas renamed `_v11`
#print axioms Goldbach.C_4d_le_C_A_v11
#print axioms Goldbach.C_v10_le_C_A_v11
#print axioms Goldbach.C_coarse_le_C_A_v11
#print axioms Goldbach.C_A_v11_sub_coarse
#print axioms Goldbach.C_formula_reported_le_C_A_v11
#print axioms Goldbach.C_le_C_A_v11_of_factor_bounds
-- A4: deprecated aliases (old names)
#print axioms Goldbach.C_4d_le_C_A
#print axioms Goldbach.C_v10_le_C_A
#print axioms Goldbach.C_coarse_le_C_A
#print axioms Goldbach.C_A_sub_coarse
#print axioms Goldbach.C_formula_reported_le_C_A
#print axioms Goldbach.C_le_C_A_of_factor_bounds
-- A5 (const44 K3): Box ↔ Sharp equalities (already present since step 2d, Cert/Close2d.lean)
#print axioms Goldbach.Cert.Box.kapU_eq
#print axioms Goldbach.Cert.Box.cbarU_eq
-- Regression (main chain; must be unchanged)
#print axioms Goldbach.Cert.Sharp.C_le_C_A
#print axioms Goldbach.Elementary.theoremA_of_propKstar
#print axioms Goldbach.Elementary.corollaryC_of_propKstar
