# Note on this record

`20261231-185855` is a run of `numerics/segment_branches.py` from this repository. The article locates the segment entry of
the bound a₀ with fixed subdivisions of [0, u_c]: 7 subintervals for the first branch (which contains Φ^♮_ζ) and 31 for the
second branch (which contains p_L). In the program u_c is `cbar` and Φ^♮_ζ is `U_zeta`. The division points are listed in the
program (`FIRST_POINTS`, `SECOND_POINTS`, as fractions of u_c) and, with the bound on each subinterval, in `subintervals.csv`.

* First branch: on every subinterval the upper bound min(sup F(I), F(m) + r sup|F'(I)|) is negative. The largest is
  −1.723068086028086 (rounded up), on [u_c/4, u_c/2].
* Second branch: on every subinterval the lower bound of F'(I) is positive. The smallest is 0.021663238178007 (rounded
  down), on [5u_c/8, 3u_c/4].
* u_c lies in [23.551705664661776, 23.551705664661777]. The second branch at u = u_c, times (κλ)^{1/2}, lies in
  [3.264414421331732, 3.264414421331733]. The upper end of a₀ computed by `make_lemma_iplus` rounds up to 3.264414421332.

**Why this program was added.** The subdivisions were first computed by a program of the original working layout that also
does other computations and is not included. `segment_branches.py` repeats that computation with the computing functions
of `sensitivity_common.py` and lists the division points. Its bisection gives the same 7 and 31 subintervals and the same
38 bounds, bit for bit, as the earlier run.
