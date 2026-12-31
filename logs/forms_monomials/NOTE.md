# Note on this record

`20261231-175134` is a run of `numerics/forms_monomials.py` from this repository. `forms.csv` lists the 30 affine forms and
`monomials.csv` the 46 monomials of the monotonicity condition, for the parameters of the theorem. They use the
full-precision auxiliary constants and the full-precision bound a₀ ≤ 3.264414421332 (the Lean certificate uses
a₀ ≤ 326443/100000).

* Forms f1–f11 are the base forms B1–B11 of `numerics/C_4d.py`, forms f12–f30 the merged forms M1–M19. Each form is s(L + ξ),
  and `xi_rounded_down_4dp` is ξ rounded down to four decimals.
* Monomials are c N^(-a) ∏ (L + ξ_j)^(b_j). In the column `factors`, `fj` stands for L + ξ_j; the slopes are contained in c.
  `c_upper_6sig_up` is the upper end of c rounded up to six significant digits, and `margin_rounded_down_4dp` is
  a − Σ_{b_j>0} b_j/(L_* + ξ_j) rounded down to four decimals. The smallest margin for a > 0 is that of monomial 10
  (lower end 0.217986870609).
* Monomial 2 has c = a₀; its upper end rounds up to 3.26442. Monomial 11 is λ/4 = 667/5000 = 0.1334 exactly; the list gives the
  upward rounding 0.133401 of the upper end of its ball. Monomial 12 is i₀⁺/L with i₀⁺ = 0.

**Earlier files.** The files `estar_monomials.json` in `logs/4d_C_A6sharp/20261127-153308` and
`logs/Nplus_update/20261128-003312/official` were written before the sharper bound for a₀. Monomial 2 there has the earlier
value a₀ ≤ 7.429354747309; the enclosures of the other 45 monomials are identical to this list. The file in
`logs/4d_C/20261126-221304` belongs to an earlier stage of the computation, with other values of a₁ and a₀.
