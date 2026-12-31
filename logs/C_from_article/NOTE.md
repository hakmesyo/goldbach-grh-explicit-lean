# Note on this record

`20261231-175329` is a run of `numerics/independent4/C_from_article.py` from this repository (option `--workers 1`). It
compares 222 values with the records `logs/sensitivity/20261231-175254` and `logs/S1_independent/20261130-165856`. All agree
within the relative tolerance 1e-6; the relative differences are below 1.24e-9 (largest in absolute value −1.2329866e-9,
key `largest_relative_difference` of `metrics.json`).

In this record, "constant for all X >= 4" (also in the check `constant for all X >= 4 is <= 291/100`) is C without the last
term of its formula (upper end 2.900668567121). It is not the constant 2.16 of the corollary in the article, which is computed
by `numerics/corollary_X0.py` (see `logs/corollary_X0/NOTE.md`).
