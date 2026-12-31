# Note on this record

`20261231-175101` is a run of `numerics/corollary_X0.py` from this repository. It computes the constant of the bound for every
X ≥ 4 from the blocks above X₀ = 4·10^18, in two variants:

* V1: C_cor ≤ 2.333044049437 (two decimals, rounded up: 2.34);
* V2 (i₀ kept with its sign): C_cor ≤ 2.154611073812 (two decimals, rounded up: 2.16). This is the constant of the
  corollary in the article.

All conditions of both variants hold (`metrics.json`, keys `V1.conditions_hold`, `V2.conditions`, `V2.conditions_hold`). Before
the evaluation at X₀ the program reproduces the recorded values at N = N_*: C ≤ 1553202849607/500000000000 and the constant
without the last term of the formula ≤ 2900668567121/10^12 (key `check_at_N_star`). In that key, `C_cor` denotes this value;
the keys `C_cor_V1` and `C_cor_V2` hold the constants of the corollary. `corollary_X0_independent.py` calls the value `C'`.

**Separate program.** `numerics/independent4/corollary_X0_independent.py` computes the same two constants with the computing
functions of `numerics/independent4/C_from_article.py`, which were written from the text of the article alone. Its record is
`logs/corollary_X0_independent/20261231-175439`: C_cor ≤ 2.333044049429055 (V1) and C_cor ≤ 2.154611073804458 (V2), all
conditions hold. The two programs use slightly different upper bounds for the auxiliary constants. Their upper ends of the two
constants and of the intermediate quantities differ by a relative amount of at most 3.5e-12 (17 quantities; program
`numerics/independent4/compare_corollary.py`, record `logs/corollary_X0_compare/20261231-210011`, key
`largest_abs_rel_diff_2sig_up` of `metrics.json`).

These constants use the numerical verification of the binary Goldbach conjecture up to 4·10^18. They are computed by the
programs and are not proved in Lean; Lean proves the theorem and the corollary with the constant 3.11.
