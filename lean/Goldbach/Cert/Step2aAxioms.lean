import Goldbach.Cert.Compose

/-!
# Axiom audit of the step-2a certificates (Phase 5, step 2a)

`#print axioms` for every certified item; the recorded build
(`code/scripts/faz5_step2a_build.sh`) keeps the output in `results/faz5_step2a/<run>/`.
Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

-- primes / Euler products (N16–N20)
#print axioms Goldbach.Cert.primes10k_gaps
#print axioms Goldbach.Cert.primesBelow_10001_subset
#print axioms Goldbach.Cert.c8b_le
#print axioms Goldbach.Cert.chalf_le
#print axioms Goldbach.Cert.cT_le
#print axioms Goldbach.Cert.cg_le
#print axioms Goldbach.Cert.C2m_ge
-- series constants (N12–N14)
#print axioms Goldbach.Cert.cTheta_le
#print axioms Goldbach.Cert.ce_le
#print axioms Goldbach.Cert.enc_f1
#print axioms Goldbach.Cert.cLambda_le
-- K⁺_* chain (N15, N21, N24, N28–N31, N35, N36)
#print axioms Goldbach.Cert.Sharp.enc_cL11
#print axioms Goldbach.Cert.Sharp.enc_F2
#print axioms Goldbach.Cert.Sharp.enc_d0
#print axioms Goldbach.Cert.Sharp.enc_R1
#print axioms Goldbach.Cert.Sharp.enc_sigS
#print axioms Goldbach.Cert.Sharp.enc_eI
#print axioms Goldbach.Cert.Sharp.enc_JZ
#print axioms Goldbach.Cert.Sharp.enc_JH
#print axioms Goldbach.Cert.Sharp.enc_B1
#print axioms Goldbach.Cert.Sharp.enc_B2
#print axioms Goldbach.Cert.Sharp.enc_s
#print axioms Goldbach.Cert.Sharp.enc_i
#print axioms Goldbach.Cert.Sharp.enc_j
#print axioms Goldbach.Cert.Sharp.enc_b
#print axioms Goldbach.Cert.Sharp.enc_Kp
#print axioms Goldbach.Cert.Sharp.enc_eta
#print axioms Goldbach.Cert.Sharp.enc_Nterm
-- Lemma U, a₁ (N25)
#print axioms Goldbach.Cert.Sharp.enc_a1Val
-- conditions (N01–N06, N09, N11, N27)
#print axioms Goldbach.Cert.Sharp.cond_C1
#print axioms Goldbach.Cert.Sharp.cond_C2
#print axioms Goldbach.Cert.Sharp.cond_C3a
#print axioms Goldbach.Cert.Sharp.cond_C3b
#print axioms Goldbach.Cert.Sharp.cond_C4a
#print axioms Goldbach.Cert.Sharp.cond_C4b
#print axioms Goldbach.Cert.Sharp.cond_C7
#print axioms Goldbach.Cert.Sharp.cond_Estar_i
#print axioms Goldbach.Cert.Sharp.cond_i0_neg
#print axioms Goldbach.Cert.Sharp.enc_kapm
-- composition (N37): conditional form and final form with the step-2b certificates
#print axioms Goldbach.Cert.Sharp.C_formula_bounds_le
#print axioms Goldbach.Cert.Sharp.C_le_C_A_of_step2b
#print axioms Goldbach.Cert.Sharp.enc_a0Val
#print axioms Goldbach.Cert.Sharp.C_le_C_A
