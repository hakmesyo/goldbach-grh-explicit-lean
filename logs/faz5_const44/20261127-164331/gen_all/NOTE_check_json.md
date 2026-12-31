# Note on `check.json`

`check.json` in this folder belongs to the certificate of versions 1.0.0 and 1.0.1. It was written by
`numerics/lean_certs/gen_all.py` (through `check_sharp.py`) with the input bound a₀ ≤ 186/25 of that certificate, for
which the constant is at most 4.3533 (C_A = 22/5).

The current certificate uses the smaller bound a₀ ≤ 326443/100000 (`Goldbach.Cert.Box.A0I`) and gives
C ≤ 3.107446183452 (C_A = 311/100). The comparison of the generated Lean definitions with the full-precision formulas at
the input bounds of the current certificate is

* program: `numerics/lean_certs/check_sharp_current.py`
* record: `logs/check_sharp_current/20261231-175059`

That program also repeats the comparison of `check.json` and finds the same values. The files of this folder are
unchanged; this note was added in version 1.2.0.
