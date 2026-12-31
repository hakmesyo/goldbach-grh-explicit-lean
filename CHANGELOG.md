# Changelog

The Lean development, the programs and the records are versioned together. The constant of the formal theorem is
`C_A` in `lean/Goldbach/Statement.lean`.

## 1.2.0 (31 December 2026)

Programs and records added; no change in `lean/`. The 140 files of `lean/` (sources, `lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`) are byte-identical to version 1.1.0. The theorem, its constant C_A = 311/100, the statement hashes
and the records of the build and of the kernel replay are those of version 1.1.0.

Added

* `numerics/sensitivity.py`, `numerics/sensitivity_common.py`: sensitivity of the constant to the parameters, the constants
  for the thresholds X_0 = 10^20 and 10^25, and C without the last term of its formula (upper end 2.900668567121; not the
  constant of the corollary, see `numerics/corollary_X0.py`).
  Record: `logs/sensitivity/20261231-175254`, with `logs/sensitivity/NOTE.md`.
* `numerics/lean_certs/check_sharp_current.py`: comparison of the generated Lean definitions with the full-precision
  formulas at the input bounds of the current certificate (a₀ ≤ 326443/100000). Record:
  `logs/check_sharp_current/20261231-175059`.
* `numerics/independent4/C_from_article.py`: the constant, C without its last term and the sensitivity table recomputed
  by a separate program that was written from the text of the article alone. Record: `logs/C_from_article/20261231-175329`
  (222 values agree with the records of the other programs, relative differences below 1.24e-9), with
  `logs/C_from_article/NOTE.md`.
* `numerics/corollary_X0.py`: the constant of the corollary (every X ≥ 4) from the blocks above X₀ = 4·10^18, in two
  variants (upper ends 2.333044049437 and 2.154611073812; the second, rounded up to 2.16, is the constant in the article),
  with the conditions of both. Record: `logs/corollary_X0/20261231-175101`, with `logs/corollary_X0/NOTE.md`.
* `numerics/independent4/corollary_X0_independent.py`: the same two constants with the computing functions of
  `C_from_article.py`. Record: `logs/corollary_X0_independent/20261231-175439`.
* `numerics/independent4/compare_corollary.py`: the relative differences between the records of the two programs above
  (upper ends of 17 quantities, exact rational arithmetic; largest at most 3.5e-12). Record:
  `logs/corollary_X0_compare/20261231-210011`.
* `numerics/forms_monomials.py`: the 30 affine forms and 46 monomials of the monotonicity condition with the current a₀.
  Record: `logs/forms_monomials/20261231-175134` (`forms.csv`, `monomials.csv`), with `logs/forms_monomials/NOTE.md`.
* `numerics/segment_branches.py`: the fixed subdivisions of [0, u_c] (7 and 31 subintervals) with which the article locates the
  segment entry of a₀; the division points are listed in the program. The subdivisions were first computed by a program of
  the original working layout that is not included; this program repeats that computation with the computing functions of
  `sensitivity_common.py` and gives the same subintervals and bounds. Record: `logs/segment_branches/20261231-185855`, with
  `logs/segment_branches/NOTE.md`.
* `docs/paper_lean_map.md`: table of the numbered statements of the article and their Lean declarations and files, with the
  conventions of the comparison.
* `logs/faz5_const44/20261127-164331/gen_all/NOTE_check_json.md`: the comparison archived there belongs to the certificate
  of versions 1.0.x (a₀ ≤ 186/25). The archived files are unchanged.
* `CHANGELOG.md`. The section "What changed from v1.0.1 to v1.1.0" of the README was moved here.

The constants for every X ≥ 4 computed by these programs use the numerical verification of the binary Goldbach conjecture up
to 4·10^18 and are not proved in Lean. Lean proves the theorem and the corollary with the constant 3.11.

Changed

* `README.md`: table of the article's quantities with program and record, commands for the new programs, and a list of the
  programs that were run from an unpacked copy of this repository. The commands are given for PowerShell and for a POSIX
  shell. References to an "arXiv version" of the article were corrected: versions 1.0.0 and 1.0.1 belong to an earlier
  version of the article with C = 4.4. New: the constants of `D2_BW` agree with the published journal version of the source;
  the definition of E(X) counts the even n with 4 ≤ n ≤ X. The title is the present title of the article. The value
  2.900668567121 is described as C without the last term of its formula; the constant of the corollary is 2.16.
* `scripts/verify_hashes.py`: a message instead of an error trace when the folder given with `--packages` does not exist,
  and comments (the hashes are listed in `README.md`). `.gitattributes`: comments only.
* `CITATION.cff`, `.zenodo.json`: version, description, identifiers, title of the archive (the present title of the article)
  and title of the article; `.zenodo.json` also lists the Zenodo record of a preprint of the article
  (10.5281/zenodo.24825584), which the `.zenodo.json` of version 1.1.0 did not list.
* Records and program comments outside `lean/`: words that refer to the internal development process (internal
  checking steps, roles, the internal working files and their names, paths into the private folder of the article
  sources) are masked as `<internal>`. In programs only comments and docstrings changed. `README.md` lists the five
  classes of places where such a word is kept because a program uses it or a re-run reproduces it. A local folder path
  in `logs/L34_prep2/20261201-160840/guardtest/log.txt` is masked as `<project>`. The masked files are listed in
  `MASKED_FILES.tsv`.
* `MASKED_FILES.tsv`, `MANIFEST.sha256`: rows of the new and the masked files. `.gitignore`: output folder `/out/`.

## 1.1.0 (2 December 2026)

Commit `75659d8c49715c4e8acbfeadd0a8e8fb5963ab92`, https://doi.org/10.5281/zenodo.24739292

* **Uniform bound for the main term.** In its proof, the maximum of the bound for the principal character (ζ branch) and
  the bound under the zero-density input (D1 branch) is split by the elementary inequality
  max(X, ΛΦ + Y) ≤ ΛΦ + max(X − Λ₀Φ, Y) (Φ > 0, Λ ≥ Λ₀), with Λ₀ = max(L_*/2, −log(tκ)). After this split the ζ branch no
  longer enters the constant term: a₀ drops from 7.429354747309 to a₀′ ≤ 3.264414421332, and a₁ is unchanged. The
  full-precision value of the constant becomes C ≤ 1553202849607/500000000000 = 3.106405699214
  (`logs/S1_rigorous/20261130-165231/metrics.json`, `scenarios.full.iplus`), and the second program gives
  C ≤ 3.1064056986020 (relative difference −1.97·10^-10; `logs/S1_independent/20261130-165856`,
  `logs/S1_independent_compare/20261130-170034`).
* **C_A.** The constant of the Lean theorem changes from `C_A = 22 / 5` to `C_A = 311 / 100`. The Lean certificate gives the
  boxed bound C ≤ R = 776861545863/250000000000 = 3.107446183452 and proves `C_le_C_A : C ≤ C_A` without hypotheses
  (margin 311/100 − R = 638454137/250000000000 ≈ 0.002553816548; `logs/faz5_L34/20261201-1751/metrics_check.json`, key
  `C_le_C_A_margin`). The certified upper bound for a₀′ in Lean is `A0I = 326443/100000`
  (`logs/faz5_L34/20261201-1751/cert/cert_metrics.json`).
* **Lean files.** 16 of the 140 files of `lean/` differ from v1.0.1: `Statement.lean` (the two literals `22 / 5` →
  `311 / 100`), `Basic.lean`, `Hypotheses.lean`, `TheoremA.lean`, `Final.lean`, `Elementary/Chebyshev.lean`,
  `Analytic/{LemmaUAnalytic,LowOrder,Montage,VarAssembly}.lean`, `Cert/{BoxLemmaU,Close2c,Close2cBasic,Close2d,Compose,
  Const44Axioms}.lean`. No file was added or removed.
* **Records.** The Lean records of this version are in `logs/faz5_L34/20261201-1751` (clean build, kernel replay, checks),
  with the preparation and the extra dry test in `logs/L34_prep2/20261201-160840` and information measurements taken
  afterwards in `logs/L34_post_info/20261201-200122`. The numerical records of the new bound are `logs/S1_rigorous`,
  `logs/S1_ratios`, `logs/S1_independent`, `logs/S1_independent_compare`.
* **The logs of v1.0.x are kept unchanged.** The records `logs/faz5_M8*`, `logs/faz5_docfix`, `logs/freeze_lean_v8_1`,
  `logs/faz5_const44` and `logs/statement_hash` were made with the Lean tree of v1.0.0/v1.0.1 (C_A = 22/5). They document
  the earlier version and the unchanged parts of the method.

## 1.0.1 (1 December 2026)

Commit `bbe254ad826752eb2f8b9a32c0a771bab6e15fb7`, https://doi.org/10.5281/zenodo.24716898 (C_A = 22/5)

## 1.0.0 (1 December 2026)

Commit `7188e4a66227227b780be2394d67de5ee501ff25`, https://doi.org/10.5281/zenodo.24715112 (C_A = 22/5)
