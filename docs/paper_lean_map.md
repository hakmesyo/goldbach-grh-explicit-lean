# Statements of the paper and their Lean counterparts

This table accompanies the paper *An explicit bound for the exceptional set in the binary Goldbach problem under GRH* and release
v1.2.0 of the Lean development. It relates the numbered statements of the paper to the Lean declarations. Statements are named by
their number and title in the paper. Names are given without namespaces. Files are given relative to the directory `lean/Goldbach`
and without the extension `.lean`. The comments in the repository use the labels and numbers of the development, which differ from
the numbering of the paper. Symbols follow the paper.

Statement, equation and table numbers refer to the version of the paper that cites release v1.2.0.

Conventions for the whole table:

- In Lean, $b$, $\lambda$, $\kappa$ and $N_*$ have the values of Table 1 of the paper.
- Where the paper assumes (GRH), the Lean statement assumes (GRH) for all characters together with Inputs A and B, as far as they are
  needed.
- *Exact* means that, with these conventions, the listed declarations together give the statement of the paper.
- *Partial* means that Lean proves the form described in the remark. Unless the remark says otherwise, this is the form that the
  formal proof uses.
- *Paper only* means that the statement has no Lean counterpart. The formal proof does not use it.


## Main results and inputs

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Theorem 1.1 | `mainTheorem_holds`, `final_theoremA` | `StatementBridge`, `Final` | Exact, for integers $X$ (Remark 2.1(ii)). |
| Corollary 1.2 | `corollary_holds`, `final_corollaryC` | `StatementBridge`, `Final` | Partial: constant $3.11$, for integers $X$; the verification of Oliveira e Silva, Herzog and Pardi (2014) is a hypothesis. |
| Input A, Input B | `D1_BMOR`, `D2_BW`, `D1_BMOR_imp_D1_used` | `Hypotheses` | Named hypotheses. The third declaration derives the bounds for $N(T,\chi)$ that the proof uses. |

## Section 2

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Equation (2.1) | `P5a`, `P5a_summable` | `Elementary/RamanujanSums` | Exact. |
| Equation (2.3) | `zeroCountL_le_NplusD1`, `zeroCountZeta_le_NplusZeta` | `Analytic/ZeroMajorants` | Exact. |
| Equation (2.4) | `lemmaW2` | `Analytic/ZeroSets` | Exact. |
| Equation (2.5) | `cond_C1`, `cond_C2`, `cond_C3a`, `cond_C3b`, `cond_C4a`, `cond_C4b`, `cond_C7` | `Cert/Compose` | Exact. |
| Equation (2.6) | `S1`, `S2`, `Q_le`, `lt_Q_add_one`, `S3_lower` | `Analytic/LowOrder`, `Analytic/ArcBound` | Exact. |
| Remark 2.1 (Hypotheses) | – | – | Paper only. |

## Section 4

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Equation (4.1), Equation (4.2) | `fGen_sq_eq`, `P1_parseval`, `P1_parseval_Mfun` | `Analytic/ParsevalP1` | Exact. |
| Equation (4.3), Equation (4.4) | `laplace_Yb_sq`, `integral_core_normYb_sq`, `integral_core_normYb_sq_le` | `Analytic/Laplace` | Exact. |
| Lemma 4.1 (Farey arcs and cores) | `arc_exists`, `arc_unique`, `arc_beta_le`, `core_lt_arc`, `core_disjoint`, `gap_beta` | `Analytic/Farey` | Exact. |
| Lemma 4.2 (Main-term function) | `norm_Mfun_le`, `P2_5_cross`, `P2_5_L2` | `Analytic/MajorArcs`, `Analytic/CoreIntegrals` | Exact. |

## Section 5

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma 5.1 (Character decomposition) | `P3a_main`, `tau_one` | `Analytic/ThetaBound`, `Analytic/GaussSums` | Exact; written with $\widetilde S_{\bar\chi}$ in place of $F_{\bar\chi}$. |
| Lemma 5.2 (Terms not coprime to $q$) | `logp_Sp_le`, `norm_ThetaQA_le_abs`, `ThetaAbs_le_ThetaPlus` | `Analytic/ThetaBound` | Exact; Lean proves the bound with a smaller function in place of $\Theta^+(q)$. |
| Lemma 5.3(1)–(3) (Imprimitive characters and Gauss sums) | `P3b_1`, `tau_eq_primitive`, `norm_tau_of_isPrimitive`, `norm_tau_le_sqrt` | `Analytic/ThetaBound`, `Analytic/GaussSums` | Exact. |
| Lemma 5.3(4), (5) (Imprimitive characters and Gauss sums) | `norm_tau_inv`, `inv_apply_neg_one`, `achi_primitive_inv`, `sum_norm_tau_sq`, `sum_inv_mul_char_eq` | `Analytic/GaussSums`, `Analytic/ZeroSumsConj`, `Analytic/GaussOrth` | Exact, except for the first statement in (4). Lean proves its consequence for the sums over zeros. |
| Equation (5.4) | `norm_Gamma_half_sq`, `norm_Gamma_neg_half_sq`, `inv_cosh_le` | `Analytic/GammaDecay`, `Analytic/GammaParts` | Exact. |
| Lemma 5.4 (Digamma function) | `norm_digamma_le` | `Analytic/DigammaBound` | Exact. |
| Lemma 5.5 ($L'/L$ on $\Re s=-\frac 12$) | `L11_statement_holds`, `LFunction_ne_zero_neg_half` | `Analytic/L11` | Exact for (5.5). The tail bound (5.6) is paper only; Lean uses $c_\Lambda\le16$. |
| Lemma 5.6 (Explicit formula) | `explicit_formula_certified`, `norm_zeroTerm_eq`, `summable_zeroTerm`, `left_edge_of_L11`, `integrableOn_Jcal_integrand`, `Jcal_mono_real`, `Jcal_mono_theta` | `Analytic/Certified`, `Analytic/ExplicitFormulaGRH`, `Analytic/LeftEdge`, `Analytic/ZeroSums`, `Analytic/LeftEdgeExtra` | Exact. In its proof the residues are limits; the orders of the poles are paper only. |
| Lemma 5.7 (The residue at $0$) | `ordZero_eq`, `R0_eq_R0_one_add`, `R0_one_eq_certified`, `norm_R0_one_le_Rcal_certified`, `norm_R0_le_Rcal_certified`, `Rcal_mono`, `ce_le` | `Analytic/ExplicitPrereq`, `Analytic/Certified`, `Analytic/ZeroSums`, `Cert/Series` | Exact for (1)–(3) and the monotonicity in (4). The two-sided bound for $c_e$ is paper only; Lean uses $c_e\le1$. |

## Section 6

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma 6.1(1), (2) (Sums over zeros) | `norm_zeroSum_le`, `achi_inv`, `achi_add_achi_inv`, `weighted_achi_eq` | `Analytic/ZeroSums`, `Analytic/ZeroSumsConj` | Exact. |
| Lemma 6.1(3) (Sums over zeros) | `WTh_strictAntiOn`, `tendsto_WTh`, `Zchi_le_of_count` | `Analytic/ZeroSums` | Partial: $\le$ in place of equality in the integral formula. |
| Lemma 6.1(4), (5) (Sums over zeros) | `Zchi_le_Zplusq`, `Zchi_one_le_ZplusZeta`, `Zhat_mono`, `Zchi_le_Zhat` | `Analytic/ZeroSums` | Exact. |
| Lemma 6.2 (Growth constants) | `G_D1`, `G_zeta` | `Cert/BoxN0` | Exact. |
| Lemma 6.3 (Majorants of zero sums) | `A6a_zeta`, `A6a_zeta_zero`, `A6b_q`, `A6b_q_zero`, `A6c`, `A6c_zero` | `Analytic/ZeroMajorantsA6` | Exact. |
| Lemma 6.4 (Sharper majorants) | `A6d_zeta`, `A6d_q`, `lemmaE` | `Analytic/ZeroMajorantsA6`, `Analytic/LemmaEK` | Exact. |

## Section 7

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma 7.1 (Bound on an arc), Equation (7.4) | `lemma71`, `supE_witness` | `Analytic/ArcBound` | Exact, for $N\ge N_*$; $H_q$ and $\sigma_q$ contain the smaller function of Lemma 5.2. |
| Lemma 7.2 (Curve and segment) | `curve_segment_le` | `Analytic/CurveSegment` | Exact. |
| Lemma 7.3 (Separation of $\log N$) | `split_max_le`, `Zhat_le_splitS` | `Analytic/LemmaUAnalytic` | Partial: the bound for $\Phi^{\max}_q$. The monotonicity in $t$ is part of the proof of `lemmaU_main`. |
| Lemma 7.4 | `mfun_pos`, `lemmaK`, `lemmaK_curve` | `Analytic/LemmaEK` | Exact for the first statement. Partial for the second: it is stated for $t\le t'=1$, and the formal proof reduces the case $t'=t_1$ to it by rescaling. |
| Lemma 7.5 (Bounds on the curve), Lemma 7.6 (Uniform bound for the main term) | `curve_weights`, `lemmaU_main`, `enc_a1Val`, `enc_a0Val_I` | `Analytic/LemmaUAnalytic`, `Cert/LemmaUa1`, `Cert/Compose` | Partial: $t_1=10^{-5}$ is fixed, and Lemma 7.5 is part of the proof of `lemmaU_main`. The certified bound for $a_0$ is $3.26443$. |
| Remark 7.7 (The value of $a_1$), Remark 7.8 (The value of $a_0$) | `betaT1_neg`, `bAz_sub_cstar_neg`, `gZI_le`, `bBN_nonneg`, `enc_cbar` | `Cert/BoxLemmaU`, `Cert/SharpBounds` | Partial: Lean proves and uses facts of both remarks, among them $k(t_1)<0$, $A^\natural_{1,Z_\zeta}<\frac{L_*}2c_A$, the bound $\le0$ for the first branch of $\psi_0$ on $[0,u_{\mathrm c}]$, $p_B(1,u_{\mathrm c})\ge0$ and the enclosure of $u_{\mathrm c}$. |
| Lemma 7.9 | `lemmaA9` | `Analytic/LemmaA9` | Exact. |
| Lemma 7.10 (Lower-order part) | `lemmaSigma`, `supE_le_Splus` | `Analytic/LowOrder`, `Analytic/ArcBound` | Exact; $\sigma_q$ as in Lemma 7.1. |

## Section 8

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma 8.1 (Arithmetic sums) | `A4a`, `A4a_log`, `A4b_inv_totient`, `A4b_q_div_totient`, `A4c_summable`, `A4c_tsum`, `A4d_tail_tsum`, `A4d_sq`, `A4d_log` | `Elementary/MuPhiLower`, `Elementary/ArithSums` | Exact. |
| Lemma 8.2 (Second moments of $g$) | `A5_1`, `A5_2_tsum`, `A5_3`, `A5_4_tsum` | `Elementary/RhoMoments`, `Elementary/RhoMomentsAbel` | Exact. |
| Lemma 8.3 (Averages over $a$), Equation (8.2) | `lemmaA1`, `norm_ThetaSigma_le`, `lemmaA3` | `Analytic/CoresA1`, `Analytic/CoreIntegralsA3` | Exact, with Lemma 8.3 for $N\ge N_*$ and (8.2) for integrable $\Psi$ in place of nonnegative measurable $\Psi$. |
| Lemma 8.4 (Pairing with the main term) | `Xvar_formula`, `P4a2` | `Analytic/VarBridges`, `Analytic/VarP4a2` | Exact, for $N\ge N_*$. |
| Lemma 8.5 (The $L^2$ norm of $\widetilde S$) | `P4a3` | `Analytic/VarP4a3` | Exact, for $N\ge N_*$. |
| Lemma 8.6 (The $L^2$ norm of $\Delta$) | `P4a4`, `P4a5` | `Analytic/VarP4a45`, `Analytic/VarP4a3` | Exact. |
| Lemma 8.7 (Cross term) | `Jvar_formula`, `P4e2`, `P4e3` | `Analytic/VarP4e`, `Analytic/VarP4e3` | Exact. |
| Lemma 8.8 (Main term in mean square) | `mcoef_eq`, `norm_Tq_le`, `norm_Tq_le_div`, `P4b2`, `abs_TQtail_le`, `norm_Tcal_le`, `P4b4` | `Analytic/VarP4b`, `Analytic/VarP4bArith`, `Analytic/VarP4bTcal`, `Analytic/VarP4b4` | Exact. |
| Lemma 8.9 (Variance) | `P4c` | `Analytic/VarP4c` | Exact, with any upper bound for $\sup_\mathbb T\lvert\Delta\rvert$ in place of the supremum. |
| Proposition 8.10 (Variance estimate) | `propKstar_analytic_holds`, `propKstar_numeric_full` | `Analytic/Montage`, `Cert/Close2d` | Exact, with the finite products of Lemma 10.1 at $P=10^4$ in place of $c_1,…,c_4$ in $K_*$. |

## Sections 9 and 10

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma 9.1 (Singular series) | `singSeries_ge`, `C2mP_le_C2` | `Elementary/SingularSeries` | Exact. |
| Lemma 9.2 (Prime powers) | `Rfun_le_psi_sub_theta`, `psi_sub_theta_le_P6`, `Rfun_le_gP6`, `gP6_div_antitoneOn` | `Elementary/PrimePowers` | Exact. |
| Lemma 9.3(a) (Chebyshev step and blocks) | `cheb_step` | `Elementary/Chebyshev` | Exact. |
| Lemma 9.3(b)–(d) (Chebyshev step and blocks) | `block_bound`, `blocks_induction`, `P7_c`, `P7_d` | `Elementary/Chebyshev` | Partial: the sum over $j$ in (b) is bounded within the proof, and (c), (d) assume the variance bound for all $N\ge N_*$. |
| Lemma 9.4 (Blocks above $X_0$) | – | – | Paper only, as is the constant $2.16$ of Corollary 1.2 that it gives. |
| Equation (3.6) | `C_formula_eq`, `C_le_C_I`, `C_le_C_A` | `Elementary/Chebyshev`, `Cert/Compose` | Exact, with the finite products of Lemma 10.1 at $P=10^4$ in $K_*$ and with $C_2^-=C_2^-(10^4)$: $C\le\frac{776861545863}{250000000000}$. |
| Equation (3.7), Table 4 | – | – | Paper only. |
| Lemma 10.1 (Finite products) | `c8b_le_c8bP`, `chalf_le_chalfP`, `cT_le_cTP`, `cg_le_cgP` | `Elementary/EulerMajorants` | Exact. |
| Lemma 10.2 | `J10_le`, `Jcal_one_zero` | `Cert/Quadrature`, `Analytic/CertBridges` | Partial: the final bound $1.029+1.017 c_L$. |

## Appendix A

| Paper | Lean declaration | File | Remark |
|---|---|---|---|
| Lemma A.1 | `A8_1`, `A8_1_cL11`, `A8_3`, `Jsh_mono`, `Rsh_mono` | `Analytic/A8Jsharp` | Exact. |
| Lemma A.2 | `Splus_eq_sN`, `Imaj_holds`, `Jmaj_holds`, `Bmaj_holds` | `Analytic/ArcBound`, `Analytic/VarP4a3`, `Analytic/VarP4e3`, `Analytic/VarP4b4` | Exact, with the same finite products in place of $c_1,…,c_4$. |
| Lemma A.3 | `logMono_antitone`, `A7_antitone`, `A7_of_lower` | `Cert/BoxEstar` | Partial: the condition of (2) implies that $F$ is nonincreasing. The criterion (1) is paper only. |
| Equation (A.5), Lemma A.4 | `cond_Estar_i`, `bcl0_A7`, …, `bcl45_A7`, `anti_sN`, `anti_iN`, `anti_QJZ`, `anti_QJH`, `anti_QB1`, `anti_QB2`, `KN_le` | `Cert/Compose`, `Cert/EstarMono`, `Cert/Close2c` | Exact for the six quantities, with the same finite products in place of $c_1,…,c_4$. Partial for the combined function: for $N\ge N_*$ it is at most its value at $N_*$. The condition is used in the form of Lemma A.3(2) with $L_0=30$: `cond_Estar_i` gives the positivity of the eleven base forms at $L_*$, and `bcl0_A7`, …, `bcl45_A7` give the $46$ monomial inequalities. |
| The 30 affine forms and the 46 monomials of Equation (A.5) (listed in this release) | `sN_expand`, `iN_expand`, `QJZ_expand`, `QJH_expand`, `QB1_expand`, `QB2_expand`, `B1_clo`, …, `B11_clo`, `M1_clo`, …, `M19_clo`, `gam0_nonneg`, …, `gam45_nonneg` | `Cert/EstarMono`, `Cert/EstarForms` | Exact for the expansion and the exponents, with the same finite products. For $\xi$ Lean proves rational lower bounds, and for $c$ it proves $c\ge0$. The decimal values in the lists come from the full-precision program. |
