import Goldbach.Hypotheses
import Goldbach.TheoremA
import Goldbach.Cert.Prototype

/-!
# Axiom audit, Phase 5 step 1

Definitions (named hypotheses, statements) and the prototype certificates must depend only on
`propext`, `Classical.choice`, `Quot.sound`.
-/

-- named hypotheses and counting functions
#print axioms Goldbach.zeroCountL
#print axioms Goldbach.zeroCountZeta
#print axioms Goldbach.D1_BMOR
#print axioms Goldbach.D2_BW
#print axioms Goldbach.BinaryGoldbachUpTo
-- statements
#print axioms Goldbach.TheoremA_final
#print axioms Goldbach.CorollaryC_final
#print axioms Goldbach.theoremA_final_iff
#print axioms Goldbach.E_eq_zero_of_binaryGoldbachUpTo
#print axioms Goldbach.corollaryC_of_theoremA
-- prototype numerical certificates
#print axioms Goldbach.Cert.F1_le
#print axioms Goldbach.Cert.exp_neg_y2_ge
#print axioms Goldbach.Cert.branch2_ge
#print axioms Goldbach.Cert.exp_neg_y1_ge
#print axioms Goldbach.Cert.branch1_ge
#print axioms Goldbach.Cert.m_b_ge
#print axioms Goldbach.Cert.F3_le
#print axioms Goldbach.Cert.C_formula_le
#print axioms Goldbach.Cert.C_formula_reported_le
#print axioms Goldbach.Cert.C_formula_reported_not_le
#print axioms Goldbach.Cert.C_le_of_factor_bounds
#print axioms Goldbach.C_4d_le_C_A
#print axioms Goldbach.C_formula_reported_le_C_A
#print axioms Goldbach.C_le_C_A_of_factor_bounds
-- Sürüm 1.1 (C_A = 513/100)
#print axioms Goldbach.C_v10_le_C_A
#print axioms Goldbach.C_coarse_le_C_A
#print axioms Goldbach.C_A_sub_coarse
