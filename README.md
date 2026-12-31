# An explicit bound for the exceptional set in the binary Goldbach problem under GRH: Lean 4 development and interval-arithmetic programs

This repository accompanies the article by Musa Ataş (Siirt University) on an explicit bound
E(X) ≤ (311/100) X^{1/2} (log X)^3 for every real X ≥ 4·10^18, under GRH and two cited zero-counting theorems,
where E(X) is the number of even integers n with 4 ≤ n ≤ X that are not sums of two primes.
The formal statement `Statement.mainTheorem` takes X to be a natural number; this is equivalent, because E(X) = E(⌊X⌋) and
the right-hand side increases with X. In it the assumptions are the hypotheses `GRH`, `D1_BMOR`, `D2_BW`; the development
proves its theorem `Goldbach.Final.final_theoremA` from `GRHHyp`, `D1_used` (a weaker form of `D1_BMOR`) and `D2_BW`.
It contains

* `lean/` — the Lean 4 development. `lean/Goldbach/Statement.lean` is the formal statement (it imports only Mathlib);
  `lean/Goldbach/StatementBridge.lean` proves `Statement.mainTheorem` and `Statement.corollary`;
* `numerics/` — the Python programs (ball interval arithmetic, python-flint/Arb) that evaluate the constant, the second
  programs, the generators of the certificate files in `lean/Goldbach/Cert/`, and the enclosure of H(e);
* `scripts/` — the scripts that ran the recorded builds and checks (kernel replay with `leanchecker`, root replay,
  negative tests, hashes), and `scripts/verify_hashes.py`, which recomputes the hashes listed below;
* `logs/` — the records of those runs (commands, environment, raw outputs, `metrics.json`);
* `docs/paper_lean_map.md` — a table that relates the numbered statements of the article to their Lean declarations;
* `CHANGELOG.md` — what changed between the versions.

The article is the reference for what is proved and for the trusted base; this file only says how to rebuild and check.

**Constants proved in Lean and constants computed by the programs.** Lean proves the theorem (every X ≥ 4·10^18) and the
corollary (every X ≥ 4; `Statement.corollary` takes the verification of the binary Goldbach conjecture up to 4·10^18 as the
hypothesis `BinaryGoldbachUpTo (4 * 10 ^ 18)`), both with the constant 311/100 = 3.11. The constant 2.16 of the corollary in
the article is computed by `numerics/corollary_X0.py` (variant V2, upper end 2.154611073812; variant V1 gives 2.333044049437)
and recomputed by `numerics/independent4/corollary_X0_independent.py`. It uses the numerical verification of the binary
Goldbach conjecture up to 4·10^18 and is not proved in Lean. The value 2.900668567121 of `numerics/sensitivity.py` is not the
constant of the corollary. It is the constant C of the theorem without the last term N_*/(2 X₀^{1/2} (log X₀)^3) of its
formula (the contribution of the even integers up to N_*), at the parameters of the theorem and X₀ = 4·10^18.

## Repository, archive and release versions

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* All versions (concept DOI): https://doi.org/10.5281/zenodo.24715111

| Version | Constant in the theorem | Belongs to | Archive |
|---|---|---|---|
| **v1.2.0** (this version) | C_A = 311/100 = 3.11 | the article with C = 3.11 | version DOI assigned by Zenodo at release |
| v1.1.0 (commit `75659d8c49715c4e8acbfeadd0a8e8fb5963ab92`) | C_A = 311/100 = 3.11 | the article with C = 3.11 | https://doi.org/10.5281/zenodo.24739292 |
| v1.0.1 (commit `bbe254ad826752eb2f8b9a32c0a771bab6e15fb7`) | C_A = 22/5 = 4.4 | an earlier version of the article with C = 4.4 | https://doi.org/10.5281/zenodo.24716898 |
| v1.0.0 (commit `7188e4a66227227b780be2394d67de5ee501ff25`) | C_A = 22/5 = 4.4 | an earlier version of the article with C = 4.4 | https://doi.org/10.5281/zenodo.24715112 |

**The folder `lean/` is the same in v1.2.0 and v1.1.0**, byte for byte. Version 1.2.0 adds programs and records for the
sensitivity of the constant, a comparison of the generated Lean definitions at the input bounds of the current
certificate, a separate program that recomputes the constant and was written from the text of the article alone, two
programs for the constant of the bound for every X ≥ 4 from the blocks above X₀ = 4·10^18, the list of the affine forms
and monomials of the monotonicity condition, and the fixed subdivisions for the segment entry of a₀. `CHANGELOG.md` has the
details, also for the earlier versions.

The records `logs/faz5_M8*`, `logs/faz5_docfix`, `logs/freeze_lean_v8_1`, `logs/faz5_const44` and `logs/statement_hash` were
made with the Lean tree of v1.0.0/v1.0.1 (C_A = 22/5). They document the earlier version and the unchanged parts of the
method. The records of the present Lean tree are in `logs/faz5_L34/20261201-1751`.

## Versions

| Component | Version |
|---|---|
| Lean | 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `lean/lean-toolchain` = `leanprover/lean4:v4.35.0` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (pinned in `lean/lakefile.toml` and `lean/lake-manifest.json`) |
| Python | 3.13.16 |
| python-flint | 0.9.0 (Arb), see `numerics/requirements.txt` |
| numpy, mpmath | 2.5.5, 1.4.1 |

**Tested on Windows only** (Windows 10, x86-64, Lean build `x86_64-w64-windows-gnu`, AMD Ryzen 7 5800H, 13.9 GiB).
The Linux commands below are the same steps written for a POSIX shell; they have not been run.

## Layout and correspondence with the logs

The logs were written in the original working layout. Paths in them map to this repository as follows:

| path in the logs | here |
|---|---|
| `code/lean/` | `lean/` |
| `code/numerics/` | `numerics/` |
| `code/scripts/` | `scripts/` (`scripts/verify_hashes.py` is new) |
| `results/<experiment>/<stamp>/` | `logs/<experiment>/<stamp>/` |
| `<data>/results_big/faz5_L34/20261201-1751/` | `logs/faz5_L34/20261201-1751/big/` (files ≤ 10 MB) |

Local identifiers in the copies are masked: host name → `<host>`, user home → `<user-home>`, user name → `<user>`,
project folder → `<project>`, data folder → `<data>`. Outside `lean/`, words that refer to the internal development
process (internal checking steps, roles, the internal working files and their names, and paths into the private folder of
the article sources) are replaced by `<internal>`. In programs only comments and docstrings were masked. The words are
kept in five classes of places:

* Paths that a program reads: the placeholder file that `numerics/S1_rigorous.py` hashes (created by the commands
  below), and the article files that `scripts/faz5_M8c_run.sh`, `scripts/faz5_M8c_mini_run.sh`,
  `scripts/m8c_mini_negtest.py` and `scripts/statement_hash.py` read and hash.
* Search patterns: the patterns of `scripts/L34_prep2_k5scan.py` and the block anchor in `scripts/faz5_iplus2_util.py`.
* Text that a program writes: strings in the code of `numerics/` and `scripts/` that become labels, notes or source
  fields of a record, comment lines of a generated Lean file, or the `echo` lines that print the hash of a file read.
* Records of re-run programs: lines of `logs/` that hold such a text in the records of the numerical programs (and in
  `logs/faz5_L34/20261201-1751/cert/compose_iplus_block.lean.txt`), so that a re-run reproduces the record.
* Category names: the category names of the scan program in `logs/L34_prep2/20261201-160840/k5scan_*`, since masking
  them would merge two categories.

`MASKED_FILES.tsv` lists every file that differs from its original by this masking, with the SHA-256 of the original
(which is the value that other logs record, e.g. in `env.txt`, `prereg_sha256.txt` or the script freeze list) and of the
copy. The records made in version 1.2.0 name `numerics/C_4d.py`, `numerics/C_4d_A6sharp.py`, `numerics/S1_rigorous.py` and
`numerics/constants_4d_pre.py` with the SHA-256 that their copies had before the `<internal>` masking (a change of
comments only); the head of `MASKED_FILES.tsv` lists these values. The Lean sources and `Statement.lean` are not masked.
`MANIFEST.sha256` lists the SHA-256 of every file of this repository.

The Lean tree `lean/` is byte-identical to the source freeze of the recorded build (made for v1.1.0)
(140 files: 137 `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; list in
`logs/L34_prep2/20261201-160840/source_freeze_sha256.txt`, SHA-256 of that file
`73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba`). The record checked at the start and end of every
phase that the source tree was equal to this list (`logs/faz5_L34/20261201-1751/verify_src_*.json`). The 14 scripts
of the record are frozen in `logs/L34_prep2/20261201-160840/scripts_freeze_sha256.txt`
(`f56d6c2758e4901b066ad046b168a8839fc6423d9e2c0b65b418b620587a0fa7`); their copies here are masked where they contain
local paths or, in comments, internal words (see `MASKED_FILES.tsv`).

The development has 137 modules: the root `Goldbach`, which consists of import lines, the 131 modules it imports
directly or indirectly, and five auxiliary pilot modules `lean/Goldbach/Pilot/*.lean`, which import only Mathlib and
are not used in the proof; the root does not import them. The recorded build compiled them separately, and the axiom
scan includes them.

Not included: two exploratory float64 programs (`explore_S1_a0.py`, `explore_S1_leandeps.py`) that were used to choose
the variant of the uniform bound for the main term before the rigorous computation; no number of the article comes from
them.

## Notes on source comments

The comments in the Lean sources and in the scripts were written during development and were not all updated later.
The following points correct or explain them; the Lean code itself is not affected.

* Three comments say that Lemma L11 is "not yet in Lean". They are out of date:
  `lean/Goldbach/Analytic/ExplicitFormulaGRH.lean`, lines 9–10; `lean/Goldbach/Analytic/LeftEdge.lean`, lines 4–5;
  `lean/Goldbach/Analytic/ExplicitFormula.lean`, lines 357–358. Lemma L11 is proved in Lean:
  `lean/Goldbach/Analytic/L11.lean`, line 330, `theorem L11_statement_holds`.
* Several comments call the earlier constants 22/5 and 513/100 "geçersiz" (Turkish for "invalid"), e.g. in
  `TheoremA.lean`, `Montage.lean`, `Compose.lean`, `Basic.lean`. There the word means **superseded pre-registration
  version**: the earlier values are correct bounds; they were replaced by smaller ones.
* Comments and records refer to internal development stages with short names, e.g. "Tur" (round), "M3b", "M7a", "C5",
  "Sürüm 1.5" (version of the pre-registration), and comments in the Lean sources also name internal review steps and
  working files. These are references to the development records; some of them are in `logs/`, the others are not part
  of this repository.
* **Module names containing `Axioms`.** 32 modules of the closure have `Axioms` in their names: 31 end in `Axioms`
  (e.g. `Goldbach.Axioms`, `Goldbach.Analytic.M7eAxioms`, `Goldbach.Cert.Const44Axioms`), and one is
  `Goldbach.AxiomsFaz5`. The names are historical:
  these files hold the `#print axioms` checks and meta checks of development stages. They contain no `axiom`
  declarations: the full scan of the recorded build found 0 declarations of kind `axiom` and 0 constants with axioms
  other than `propext`, `Classical.choice`, `Quot.sound` (`logs/faz5_L34/20261201-1751/metrics_check.json`,
  `axscan.summary`; `logs/faz5_L34/20261201-1751/log.txt` line 7 counts the 32 modules).
* The constants of the hypothesis `D2_BW` (0.11200, 0.12567 and 3.77417, for T ≥ e) agree with the published journal version
  of the source, C. Bellotti and P.-J. Wong, Math. Comp. 96 (2027), no. 364, 893–925, Theorem 1.1; the comments in
  `lean/Goldbach/Hypotheses.lean` that this was not verified are out of date.
* Comments and log messages are partly in Turkish.

## Building and checking the Lean development

Install elan (https://github.com/leanprover/elan); it installs Lean 4.35.0 from `lean/lean-toolchain`.
The commands follow the recorded run `logs/faz5_L34/20261201-1751` (script `scripts/faz5_L34_run.sh`, phases
`build`, `lc`, `check`, `final`): a clean build one module at a time, a kernel replay of each module in a separate
process, an audit file and negative tests.

### Linux (not run)

```sh
cd lean
lake exe cache get          # Mathlib object files; Mathlib itself is not compiled
L=../logs/faz5_L34/20261201-1751
# clean build in the recorded order: 131 modules of the closure, the root, the 5 pilot modules
for m in $(tr -d '\r' < $L/build_order.txt); do lake -v --no-cache build "$m" || echo "FAIL $m"; done
lake -v --no-cache build
for m in $(tr -d '\r' < $L/outside_order.txt); do lake -v --no-cache build "$m" || echo "FAIL $m"; done
# kernel replay: leanchecker for each of the 136 non-root modules, then the root by a script
LC="$(dirname "$(elan which lean)")/leanchecker"
tr -d '\r' < $L/lc_module_list.txt | grep -vx Goldbach |
while read -r m; do lake env "$LC" -v "$m" || echo "FAIL $m"; done
lake env lean --run ../scripts/m8b_root_replay.lean Goldbach
# audit file of the record: types, axioms of 46 named declarations, full axiom scan, C_le_C_A
lake env lean $L/big/check.lean
# negative tests
for v in P N1 N2a N2b CA311 CA310; do lake env lean $L/big/neg/$v.lean > /dev/null 2>&1; echo "$v exit=$?"; done
```

### Windows (PowerShell, not run in this form; the recorded run used Git Bash and `scripts/faz5_L34_run.sh`)

```powershell
cd lean
lake exe cache get
$L = '..\logs\faz5_L34\20261201-1751'
foreach ($m in Get-Content "$L\build_order.txt") { lake -v --no-cache build $m; if ($LASTEXITCODE -ne 0) { "FAIL $m" } }
lake -v --no-cache build
foreach ($m in Get-Content "$L\outside_order.txt") { lake -v --no-cache build $m; if ($LASTEXITCODE -ne 0) { "FAIL $m" } }
$LC = Join-Path (Split-Path (elan which lean)) 'leanchecker.exe'
foreach ($m in (Get-Content "$L\lc_module_list.txt" | Where-Object { $_ -ne 'Goldbach' })) {
  lake env $LC -v $m; if ($LASTEXITCODE -ne 0) { "FAIL $m" } }
lake env lean --run ..\scripts\m8b_root_replay.lean Goldbach
lake env lean "$L\big\check.lean"
foreach ($v in 'P','N1','N2a','N2b','CA311','CA310') { lake env lean "$L\big\neg\$v.lean" *> $null; "$v exit=$LASTEXITCODE" }
```

Expected results, as recorded (`logs/faz5_L34/20261201-1751/metrics.json`: `all_criteria_true = true`, 32 criteria):

* the clean build compiles 137 modules (131 + root + 5 pilot modules), each once, with no errors and no `sorry`
  warnings (other warnings occur; the build is not warning-free); build loop 2640 s on the recorded machine;
* each of the 136 non-root modules passes `leanchecker -v` (exit 0, only `replaying <Module>`); the root replay prints
  `M8B_ROOT parts=1 imports=133 new_constants=0` and `M8B_ROOT_OK Goldbach` (`lc_stdout_all.txt`; phase 4232 s).
  Mathlib and the Lean core are imported from their `.olean` files and are not replayed;
* the audit file prints (`out/check.out`): `L34_AXIOMS` lines for 46 named declarations, each
  `[Classical.choice, Quot.sound, propext]`, among them `Goldbach.Final.final_theoremA`,
  `StatementBridge.mainTheorem_holds`, `StatementBridge.corollary_holds`, `Goldbach.Cert.Sharp.C_le_C_A`;
  `L34_AXSCAN 5784 0 0 … pilot=103` (5784 constants of `Goldbach` and `Goldbach.*`, including auxiliary ones,
  103 of them in the pilot modules; 0 with non-standard axioms; 0 of kind `axiom`); and the type
  `Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW → ∀ (X : ℕ), 4 * 10 ^ 18 ≤ X → ↑(Goldbach.E X) ≤ 311 / 100 * √↑X * Real.log ↑X ^ 3`
  for `Goldbach.Final.final_theoremA`;
* negative tests: `P` exit 0 (unchanged statement), `N1` exit 1 (`311 / 100` replaced in the statement),
  `N2a` exit 1 (`4 * 10 ^ 18 ≤ X` replaced), `N2b` exit 1 (`BinaryGoldbachUpTo (4 * 10 ^ 18)` replaced),
  `CA311` exit 0 and `CA310` exit 1 (the certificate proof of `C ≤ C_A` goes through with the literal `311 / 100`
  and fails with `310 / 100`)
  (`out/neg_*.out`, `mkneg.json`).

Largest sampled working set of a single process (sampled every 2 s): about 3.7 GiB (3756 MiB) during the build
(`lean`), about 2.9 GiB (2948 MiB) during the replay (`leanchecker`) (`metrics_build.json`, `metrics_lc.json`, key
`memory.max_ws_mb`). `check.lean` and `neg/*.lean` were
generated by `scripts/faz5_L34_util.py` (`mkcheck`, `mkneg`) from `scripts/faz5_L34_check_body.lean` and the sources;
the copies in `big/` are the files that were run (in `check.lean` three comment lines are masked). The scripts contain the
paths of the original machine (masked) and are kept as records, not as portable tools.

## Recomputing the hashes

The script uses the standard library only (Python ≥ 3.8). The commands work as written in PowerShell and in a POSIX shell
when `python` is a Python 3 interpreter, e.g. after activating the virtual environment of the next section (on Windows
without it, `py` instead of `python`):

```sh
python scripts/verify_hashes.py                                   # Statement.lean, and the .olean lists from the recorded per-file list
python scripts/verify_hashes.py --packages lean/.lake/packages    # .olean lists from your own `lake exe cache get`
python scripts/verify_hashes.py --manifest MANIFEST.sha256        # every file of this repository
```

The second command is run after `lake exe cache get` in `lean/` (section "Building and checking the Lean development"),
which creates `lean/.lake/packages`; without that folder the script says so and exits with code 1.

* `Statement.lean`, complete file: `b63ddde78dfa4bb8c087c2f17edfb4807207888b3cc7927d3ccb4dc640d44843`.
* `Statement.lean` without comments, normalised by rule (R1)–(R5) in the docstring of `scripts/verify_hashes.py`:
  `ee398ed1e8ce3e4a5fd142131796f35c449bdc922d950ae3b71ec4fa5393432b`
  (`logs/L34_post_info/20261201-200122/metrics.json`, key `m2_statement`).
* Object files of the Mathlib package (8643 `.olean`, paths relative to the package directory):
  `4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585`.
* Object files of all packages (9049 `.olean`, paths relative to `.lake/packages`):
  `9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54`.

For v1.0.0 and v1.0.1 the two `Statement.lean` hashes were `ae3d32a8…9baa17` and `04ccd73d…1eeca0`; the object-file
lists are the same. The list format is defined in the docstring of `scripts/verify_hashes.py`. The per-file list recorded
on the build machine is `logs/faz5_M8c/20261129-234328/big/packages_olean_sha256.tsv`; the list measured after the recorded
build (`logs/L34_post_info/20261201-200122`, big file not copied) has the same SHA-256
(`4a5f86e8644724141befc71af80c63b007a605d7b8c8a4938b98bd4475134ed9`). Whether `lake exe cache get` on another
platform or at another time gives byte-identical object files has not been tested. The object files of the
development itself depend on the build; those of the recorded Windows build are listed in
`logs/faz5_L34/20261201-1751/olean_build_end.txt` (137 files, one line `hash *path` per file, written by
`scripts/faz5_L34_util.py olean`). The SHA-256 of this list file is
`985f84d027261c45117d793378edc9c752288da5bceff342dc98b265346424b4`; the lists taken at the start and end of the
kernel replay and of the checks (`olean_lc_*.txt`, `olean_check_*.txt`) are byte-identical to it.

## Running the numerical programs

Windows, PowerShell (tested), from the repository root:

```powershell
py -3.13 -m venv .venv
Set-ExecutionPolicy -Scope Process -ExecutionPolicy RemoteSigned   # lets the next line run; this window only (answer Y if asked)
.venv\Scripts\activate
pip install -r numerics/requirements.txt
```

Linux, POSIX shell (not run):

```sh
python3 -m venv .venv && . .venv/bin/activate
pip install -r numerics/requirements.txt
```

After the activation, `python` is the interpreter of the virtual environment in both shells. All commands below that start
with `python` work as written in PowerShell and in a POSIX shell; the PowerShell lines were run as written on Windows.

All programs are deterministic; `--seed` is recorded only. The exceptions are `independent4/C_from_article.py` and
`independent4/corollary_X0_independent.py`, which draw test values of N for their identity checks from their seed (default
20261231).

### Programs that run from the repository root

```sh
# sensitivity of the constant, larger thresholds, C without its last term (about 30 s)
python -B numerics/sensitivity.py --out out/sensitivity --seed 0 --compare logs/sensitivity/20261231-175254/metrics.json
# generated Lean definitions against the full-precision formulas, at the bounds of the current certificate (about 1 s)
python -B numerics/lean_certs/check_sharp_current.py --out out/check_sharp --seed 0
# the constant and the sensitivity table recomputed by a separate program (about 30 s; about 1 min with --workers 1)
python -B numerics/independent4/C_from_article.py --out out/C_from_article
# constant of the corollary (all X >= 4) from the blocks above X_0, variants V1 and V2 (about 30 s)
python -B numerics/corollary_X0.py --out out/corollary_X0 --seed 0
# the same two constants recomputed by a separate program (one process, about 1 min)
python -B numerics/independent4/corollary_X0_independent.py --out out/corollary_X0_independent --seed 20261231
# relative differences between the records of these two programs (standard library only, about 1 s)
python -B numerics/independent4/compare_corollary.py --out out/compare_corollary --seed 0
# the 30 affine forms and 46 monomials of the monotonicity condition (about 30 s)
python -B numerics/forms_monomials.py --out out/forms_monomials --seed 0
# fixed subdivisions for the two branches of the segment entry of a_0 (a few seconds)
python -B numerics/segment_branches.py --out out/segment_branches --seed 0
```

Each exits with code 0 if and only if all its checks hold. Every upper bound that they print is rounded upward and every
lower bound downward.

* `sensitivity.py` writes `sensitivity_table.csv`, `metrics.json` and `log.txt`; with `--compare` it requires every value of
  the recorded run to be reproduced exactly.
* `check_sharp_current.py` reads the bound of a₀ from `lean/Goldbach/Cert/BoxLemmaU.lean` and the other input bounds from
  `lean/Goldbach/Cert/SharpBounds.lean`.
* `C_from_article.py` does not use the other programs; it compares its results with the records of `sensitivity.py` and of
  `independent3/S1_isolated.py` (relative tolerance 1e-6).
* `corollary_X0.py` uses the computing functions of `sensitivity_common.py`. Before the evaluation at X₀ it reproduces the
  recorded constant C and the recorded value of C without its last term at N = N_* (key `check_at_N_star`).
* `corollary_X0_independent.py` uses the computing functions of `C_from_article.py` (copied, not imported) and no other
  program of this repository.
* `compare_corollary.py` reads the records `logs/corollary_X0/20261231-175101` and
  `logs/corollary_X0_independent/20261231-175439` and computes, in exact rational arithmetic, the relative differences of
  the upper ends of 17 quantities; it rounds the largest one upward (key `largest_abs_rel_diff_2sig_up`).
* `forms_monomials.py` writes `forms.csv` and `monomials.csv` and compares the monomials with the list in
  `lean/Goldbach/Cert/BoxEstar.lean`.
* `segment_branches.py` lists the division points of its subdivisions in the constants `FIRST_POINTS` and `SECOND_POINTS`
  and writes `subintervals.csv`. For comparison with an earlier run it also writes each bound as a binary floating-point
  number (`float`, `bound_float`), rounded to nearest.

See also the notes `logs/sensitivity/NOTE.md`, `logs/C_from_article/NOTE.md`, `logs/corollary_X0/NOTE.md`,
`logs/forms_monomials/NOTE.md` and `logs/segment_branches/NOTE.md`.

### Programs that run in the original working layout

The other programs locate their inputs and outputs relative to the layout in which they were written
(`<root>/code/numerics`, `<root>/code/lean`, `<root>/results`). To run them unchanged, recreate it:

Windows, PowerShell (tested):

```powershell
New-Item -ItemType Directory -Force work\code\notes, work\state | Out-Null
Copy-Item -Recurse numerics work\code\numerics
Copy-Item -Recurse lean work\code\lean
Copy-Item -Recurse logs work\results
New-Item -ItemType Directory -Force work\results\_progress, work\gen_lean | Out-Null
Set-Content work\code\notes\S1_iplus_lemma.md placeholder
Set-Content work\state\definitions.md placeholder
cd work
python -B code/numerics/S1_rigorous.py --out results/S1_rigorous/rerun --seed 0
```

Linux, POSIX shell (not run):

```sh
mkdir -p work/code/notes work/state
cp -r numerics work/code/numerics
cp -r lean work/code/lean
cp -r logs work/results
mkdir -p work/results/_progress work/gen_lean
echo placeholder > work/code/notes/S1_iplus_lemma.md
echo placeholder > work/state/definitions.md
cd work
python -B code/numerics/S1_rigorous.py --out results/S1_rigorous/rerun --seed 0
```

`S1_rigorous.py` writes the SHA-256 of the two placeholder files into its `env.txt`; their contents are not used. The exact
command of every recorded run is in `logs/<experiment>/<stamp>/command.txt`. For the generators of the certificate files
(in `work`; the commands work as written in PowerShell and in a POSIX shell):

```sh
# gen_all.py needs the record of C_lean_sensitivity.py at this place
python -B code/numerics/C_lean_sensitivity.py --out results/4d_C_lean/20261126-231232 --seed 0
python -B code/numerics/cert_box_2b.py --params 1.3 --lean-dir gen_lean --out results/cert_rerun/cert_box --seed 0
python -B code/numerics/lean_certs/gen_all.py --params 1.3 --lean-dir gen_lean --out results/cert_rerun/gen_all --seed 0
python -c "import os; os.makedirs('results/cert_rerun/gen_estar', exist_ok=True)"
python -B code/numerics/lean_certs/gen_estar_2c.py --params 1.3 --lean-dir gen_lean --ref results/cert_rerun/cert_box/cert_python.json --bounds results/cert_rerun/gen_all/bounds.json --out results/cert_rerun/gen_estar --seed 0
python -B code/numerics/cert_box_iplus.py --out results/cert_rerun/iplus --base results/faz5_L34/20261201-1751/big/frozen_BoxLemmaU.lean --seed 0 --compose-doc iplus2
```

The option `--lean-dir gen_lean` writes the generated Lean files to a separate folder. `cert_box_iplus.py` starts from the
`BoxLemmaU.lean` of v1.0.1 (option `--base`) and checks it against
`logs/freeze_lean_v8_1/20261130-172855/sources_sha256.txt`.

### What was run from an unpacked copy of this repository

On Windows with the versions listed above, all programs of `numerics/` were run from an unpacked copy, in the two ways just
described. The outputs were compared with the records, leaf by leaf and without tolerance; times, paths and hashes were left
out of the comparison. The results equal the records, and the ten generated Lean files have the hashes recorded in
`logs/faz5_const44/20261127-164331/generated_sha256_after.txt`, with the following exceptions.

* **Programs that do not run from this repository alone.**
  * `bw_smallT.py` quotes lines from the TeX source of the cited paper arXiv:2412.15470v2 (`src/main.tex`), which is not
    included. Download the source from arXiv and set its path in the constant `SRC`; the output then equals the record.
    `bw_smallT_robust.py` checks the same range without the source.
  * `paper_numbers.py` collects table values of versions 1.0.x and reads three records that are not included.
  * `lean_certs/slack_2b.py` is a diagnostic program for an earlier form of the certificate and does not work with the
    present `params.py` and `gen_sharp.py`. No number of the article comes from it.
* **`paper_numbers_v4.py`.** In a new run the entry `5_bmorEll/Close2cBasic_source/same_as_compiled_in_const44` of
  `metrics.json` is `false`; in the record `logs/paper_numbers_v4/20261127-175110` it is `true`. The reason is that
  `lean/Goldbach/Cert/Close2cBasic.lean` changed in version 1.1.0. All other values are the same.
* **Records of 26 and 27 November 2026.** They were made with the previous version of `constants_4d_pre.py`; one branch of a
  counting function was removed on 28 November 2026 (hashes and comparison in `logs/Nplus_update/20261128-003312`). A run
  with the present version differs from `logs/4d_pre/20261126-211505`, `logs/4d_pre_n0split/20261126-211804`,
  `logs/4d_C/20261126-221304`, `logs/4d_C_A6sharp/20261127-153308` and `logs/D1_weaken_impact/20261127-231447` in the
  iteration counters of the maximisation and, in `logs/4d_pre/20261126-211505`, in one upper bound of the growth constant for ζ
  (6.182107 in the record, 6.182106 now). All other values, in particular C, are the same.
* **Programs without a `metrics.json` in `logs/`.** For `independent/C_recheck.py` the printed output is recorded
  (`logs/Nplus_update/20261128-003312/C_recheck_stdout.txt`); it is the same up to times and the output path. `C_lean_sensitivity.py` has no
  record here; it was run to supply the input of `gen_all.py`. `Nplus_compare.py` only compares two records.

### Quantities of the article, programs and records

| Quantity in the article | Program | Record |
|---|---|---|
| table of the factors of C, full-precision column; full-precision value C ≤ 3.106405699214; conditions on the parameters | `S1_rigorous.py` (uses `C_4d_A6sharp.py`, `C_4d.py`, `constants_4d_pre.py`, `C_lean_sensitivity.py`) | `logs/S1_rigorous/20261130-165231` (`scenarios.full.iplus`); the same quantities at every point of the sensitivity grid: `logs/sensitivity/20261231-175254` |
| table of the factors of C, Lean-certified column; C ≤ 776861545863/250000000000 = 3.107446183452 ≤ 311/100 | `cert_box_iplus.py`, `lean_certs/check_sharp_current.py` | `logs/faz5_L34/20261201-1751/cert` (`R_new`, `A0I`), `logs/check_sharp_current/20261231-175059`; for the factors that do not depend on a₀ also `logs/faz5_const44/20261127-164331/gen_all/bounds.json` |
| table of the auxiliary constants, full-precision column (Euler products with cut 10^8, series, integrals, growth constants) | `constants_4d_pre.py`, `n0_split_4d_pre.py` | `logs/4d_pre/20261126-211505`, `logs/4d_pre_n0split/20261126-211804`, `logs/Nplus_update/20261128-003312` |
| table of the auxiliary constants, Lean-certified column (cut 10^4) | `lean_certs/gen_all.py`, `cert_box_2b.py`, `cert_box_iplus.py` | `logs/faz5_const44/20261127-164331`, `logs/faz5_L34/20261201-1751/cert` |
| **sensitivity table** (one parameter changed at a time) | `sensitivity.py` | `logs/sensitivity/20261231-175254` (`sensitivity_table.csv`, `metrics.json`) |
| **row X₀ of the sensitivity table** (X₀ = 10^20, 10^25, 10^30, 10^40; upper ends for the first two 2.933776785583, 2.900722172180) | `sensitivity.py` | the same record, rows `X_0 = 1e20`, `X_0 = 1e25`, `X_0 = 1e30`, `X_0 = 1e40` |
| C without the last term N_*/(2 X₀^{1/2} (log X₀)^3) of its formula, at the parameters of the theorem (upper end 2.900668567121); not the constant of the corollary, which is in the row of `corollary_X0.py` | `sensitivity.py` | the same record, last row (labelled `corollary`); key `corollary_constant` of `metrics.json` |
| **numerical comparison of the generated Lean definitions with the full-precision program** at the rational input bounds of the Lean certificate | `lean_certs/check_sharp_current.py` | `logs/check_sharp_current/20261231-175059` |
| second program for the uniform bound and for C (C ≤ 3.1064056987) | `independent3/S1_isolated.py`, `independent3/compare.py` | `logs/S1_independent/20261130-165856`, `logs/S1_independent_compare/20261130-170034` |
| recomputation of C, of C without its last term (check: at most 291/100) and of the 19 changed points of the sensitivity table by a separate program | `independent4/C_from_article.py` | `logs/C_from_article/20261231-175329` |
| **constant 2.16 of the corollary (every X ≥ 4), from the blocks above X₀** (V2, with i₀ kept: upper end 2.154611073812, rounded up to two decimals 2.16; V1: upper end 2.333044049437; conditions of both variants) | `corollary_X0.py` (uses `sensitivity_common.py`) | `logs/corollary_X0/20261231-175101`, with `logs/corollary_X0/NOTE.md` |
| the same two constants recomputed by a separate program | `independent4/corollary_X0_independent.py` | `logs/corollary_X0_independent/20261231-175439` |
| relative differences between the two corollary programs (at most 3.5e-12) | `independent4/compare_corollary.py` | `logs/corollary_X0_compare/20261231-210011` (key `largest_abs_rel_diff_2sig_up`) |
| **list of the 30 affine forms and 46 monomials of the monotonicity condition** (current a₀) | `forms_monomials.py` (uses `sensitivity_common.py`) | `logs/forms_monomials/20261231-175134` (`forms.csv`, `monomials.csv`), with `logs/forms_monomials/NOTE.md` |
| **fixed subdivisions of [0, u_c] for the two branches of the segment entry of a₀** (7 and 31 subintervals; largest upper bound of the first branch −1.723068, smallest lower bound of the derivative of the second branch 0.021663; division points in the program) | `segment_branches.py` (uses `sensitivity_common.py`) | `logs/segment_branches/20261231-185855` (`subintervals.csv`), with `logs/segment_branches/NOTE.md` |
| shares of the terms of C | `S1_ratios.py` | `logs/S1_ratios/20261130-170758` |
| certificate files in `lean/Goldbach/Cert/` (Euler products, ♯-bounds, a₁, monotonicity condition) | `cert_box_2b.py`, `lean_certs/gen_all.py`, `lean_certs/gen_estar_2c.py` (option `--params 1.3`) | `logs/faz5_const44/20261127-164331` |
| sections of `BoxLemmaU.lean` and `Compose.lean` for the bound a₀ ≤ 326443/100000 | `cert_box_iplus.py` | `logs/faz5_L34/20261201-1751/cert` (`current_equals_generated`) |
| enclosure of H(e) = 2 + 2/e − e | `H_e_enclosure.py` | `logs/H_e_enclosure/20261130-131142` |
| small-height range of the second zero-counting input | `bw_smallT.py`, `bw_smallT_robust.py` | `logs/BW_smallT/20261127-231627`, `logs/BW_smallT_robust/20261127-234439` |
| the weaker form of the first zero-counting input leaves C unchanged | `D1_weaken_impact.py` | `logs/D1_weaken_impact/20261127-231447` |
| values of versions 1.0.x: C ≤ 4.3483, second program, consistency check, collected table values | `C_4d_A6sharp.py`, `independent2/C_isolated.py`, `independent/C_recheck_A6sharp.py`, `independent/C_recheck.py`, `paper_numbers.py`, `paper_numbers_v4.py` | `logs/4d_C_A6sharp/20261127-153308`, `logs/Nplus_update/20261128-003312`, `logs/C_isolated/20261127-181248`, `logs/C_isolated/20261128-004312`, `logs/paper_numbers/20261127-142555`, `logs/paper_numbers_v4/20261127-175110` |

The certificate files generated in `logs/faz5_const44/20261127-164331` were generated for the tree of v1.0.x; since v1.1.0
`BoxLemmaU.lean` and `Compose.lean` carry in addition the sections generated by `cert_box_iplus.py`. The file
`gen_all/check.json` of that record is the comparison at the earlier bound a₀ ≤ 186/25; see the note beside it. The files
`estar_monomials.json` in `logs/4d_C/20261126-221304`, `logs/4d_C_A6sharp/20261127-153308` and
`logs/Nplus_update/20261128-003312/official` were written before the sharper bound for a₀; the list with the current a₀ is
`logs/forms_monomials/20261231-175134` (see `logs/forms_monomials/NOTE.md`).

Several programs and records label the value 2.900668567121, which is C without its last term, as a constant of the
corollary or for all X ≥ 4. In `sensitivity.py` and its record it is the point `corollary (no N_*/2 term)`, the column
`corollary_no_Nstar_term` and the key `corollary_constant`; in `sensitivity_common.C_at_x0` and in the key `check_at_N_star`
of the record of `corollary_X0.py` it is `C_cor`. `C_from_article.py` and its record call it "constant for all X >= 4"
(check `constant for all X >= 4 is <= 291/100`), and `corollary_X0_independent.py` calls it `C'`. The records are left
unchanged. The constant of the corollary in the article is 2.16, from `corollary_X0.py`; there the keys `C_cor_V1` and
`C_cor_V2` hold the constants of the corollary.

## Citation

Please cite the article:

Musa Ataş, *An explicit bound for the exceptional set in the binary Goldbach problem under GRH*.

To cite this archive, use the metadata in `CITATION.cff`.

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* All versions: https://doi.org/10.5281/zenodo.24715111
* Author ORCID: https://orcid.org/0000-0002-9406-0076

## License

Apache License 2.0 (see LICENSE).
