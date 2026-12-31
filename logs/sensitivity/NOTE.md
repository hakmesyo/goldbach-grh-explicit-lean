# Note on this record

`20261231-175254` is a run of `numerics/sensitivity.py` from this repository. It is the record of the sensitivity table, of the
constants for the larger thresholds X₀, and of the value of C without the last term of its formula.

**Comparison with earlier runs.** The same computing functions were run twice before. Those records are not included. Each was
compared with this record without tolerance:

| Earlier run | SHA-256 of its `metrics.json` |
|---|---|
| 15 December 2026, in the original working layout and under other file names | `f9d97c69d1a7dbf94f40a6f4d0450e102121bc242bb0c154a8615e6d1bf226fb` |
| `20261231-154325`, from this repository before comments in `sensitivity.py` and `sensitivity_common.py` were corrected | `4c7bb03b194848d31c3ffcf030908f60a49c4323c812ef268a09fa9721fa07fb` |

In both comparisons:

* all 21 points are the same: conditions, upper ends of C, and the enclosures of the intermediate quantities (1617 values);
* C without its last term is the same (upper end 2.900668567121);
* the settings and the summary are the same.

The records differ only in labels, messages, file names, running times and one explanatory key of `metrics.json`
(`preregistered_criterion_note`).

**The value 2.900668567121.** It is C at the parameters of the theorem without the last term N_*/(2 X₀^{1/2} (log X₀)^3) of
its formula, the contribution of the even integers up to N_*. The program and this record label it `corollary`: the point
`corollary (no N_*/2 term)`, the column `corollary_no_Nstar_term` and the key `corollary_constant`; the docstring of
`sensitivity.py` calls it the constant for all X >= 4. It is not the constant of the corollary in the article. That constant,
2.16, is computed by `numerics/corollary_X0.py` (variant V2; record `logs/corollary_X0/20261231-175101`). It uses the
numerical verification of the binary Goldbach conjecture up to 4·10^18 and is not proved in Lean; Lean proves the theorem and
the corollary with the constant 3.11.
