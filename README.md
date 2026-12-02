# A Machine-Checked Explicit Bound for Goldbach Exceptions under GRH: Lean 4 development and interval-arithmetic programs

This repository accompanies the article by Musa Ataş (Siirt University) on an explicit bound
E(X) ≤ (311/100) X^{1/2} (log X)^3 for every integer X ≥ 4·10^18, under GRH and two cited zero-counting theorems,
where E(X) is the number of even integers n ≤ X that are not sums of two primes.
In the formal statement `Statement.mainTheorem` these are the hypotheses `GRH`, `D1_BMOR`, `D2_BW`; the development
proves its theorem `Goldbach.Final.final_theoremA` from `GRHHyp`, `D1_used` (a weaker form of `D1_BMOR`) and `D2_BW`.
It contains

* `lean/` — the Lean 4 development. `lean/Goldbach/Statement.lean` is the formal statement (it imports only Mathlib);
  `lean/Goldbach/StatementBridge.lean` proves `Statement.mainTheorem` and `Statement.corollary`;
* `numerics/` — the Python programs (ball interval arithmetic, python-flint/Arb) that evaluate the constant, the second
  programs, the generators of the certificate files in `lean/Goldbach/Cert/`, and the enclosure of H(e);
* `scripts/` — the scripts that ran the recorded builds and checks (kernel replay with `leanchecker`, root replay,
  negative tests, hashes), and `scripts/verify_hashes.py`, which recomputes the hashes printed in the article;
* `logs/` — the records of those runs (commands, environment, raw outputs, `metrics.json`).

The article is the reference for what is proved and for the trusted base; this file only says how to rebuild and check.

## Repository, archive and release versions

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* All versions (concept DOI): https://doi.org/10.5281/zenodo.24715111

| Version | Constant in the theorem | Cited by | Archive |
|---|---|---|---|
| **v1.1.0** (this version) | C_A = 311/100 = 3.11 | the version of the article submitted to *Mathematics of Computation* (C = 3.11) | version DOI assigned by Zenodo at release |
| v1.0.1 (commit `bbe254ad826752eb2f8b9a32c0a771bab6e15fb7`) | C_A = 22/5 = 4.4 | the arXiv version of the article (C = 4.4) | https://doi.org/10.5281/zenodo.24716898 |
| v1.0.0 (commit `7188e4a66227227b780be2394d67de5ee501ff25`) | C_A = 22/5 = 4.4 | — | https://doi.org/10.5281/zenodo.24715112 |

### What changed from v1.0.1 to v1.1.0

* **Lemma 7.4 (uniform bound for the main term).** In its proof, the maximum of the bound for the principal character
  (ζ branch) and the bound under the zero-density input (D1 branch) is now split by the elementary inequality
  max(X, ΛΦ + Y) ≤ ΛΦ + max(X − Λ₀Φ, Y) (Φ > 0, Λ ≥ Λ₀), with Λ₀ = max(L_*/2, −log(tκ)). After this split the ζ branch
  no longer enters the constant term: a₀ drops from 7.429354747309 to a₀′ ≤ 3.264414421332, and a₁ is unchanged.
  The full-precision value of the constant becomes C ≤ 1553202849607/500000000000 = 3.106405699214
  (`logs/S1_rigorous/20261130-165231/metrics.json`, `scenarios.full.iplus`), and the second program gives
  C ≤ 3.1064056986019 (relative difference −1.97·10^-10; `logs/S1_independent/20261130-165856`,
  `logs/S1_independent_compare/20261130-170034`).
* **C_A.** The constant of the Lean theorem changes from `C_A = 22 / 5` to `C_A = 311 / 100`. The Lean certificate
  gives the boxed bound C ≤ R = 776861545863/250000000000 = 3.107446183452 and proves `C_le_C_A : C ≤ C_A` without
  hypotheses (margin 311/100 − R = 638454137/250000000000 ≈ 0.002553816548;
  `logs/faz5_L34/20261201-1751/metrics_check.json`, key `C_le_C_A_margin`). The certified upper bound for a₀′ in Lean
  is `A0I = 326443/100000` (`logs/faz5_L34/20261201-1751/cert/cert_metrics.json`).
* **Lean files.** 16 of the 140 files of `lean/` differ from v1.0.1: `Statement.lean` (the two literals `22 / 5` →
  `311 / 100`), `Basic.lean`, `Hypotheses.lean`, `TheoremA.lean`, `Final.lean`, `Elementary/Chebyshev.lean`,
  `Analytic/{LemmaUAnalytic,LowOrder,Montage,VarAssembly}.lean`, `Cert/{BoxLemmaU,Close2c,Close2cBasic,Close2d,Compose,
  Const44Axioms}.lean`. No file was added or removed.
* **Records.** The Lean records of this version are in `logs/faz5_L34/20261201-1751` (clean build, kernel replay,
  checks), with the preparation and the extra dry test in `logs/L34_prep2/20261201-160840` and information measurements
  taken afterwards in `logs/L34_post_info/20261201-200122`. The numerical records of the new Lemma 7.4 are
  `logs/S1_rigorous`, `logs/S1_ratios`, `logs/S1_independent`, `logs/S1_independent_compare`.
* **The logs of v1.0.x are kept unchanged.** The records `logs/faz5_M8*`, `logs/faz5_docfix`, `logs/freeze_lean_v8_1`,
  `logs/faz5_const44` and `logs/statement_hash` were made with the Lean tree of v1.0.0/v1.0.1 (C_A = 22/5), not with
  the `lean/` folder of this version. They document the earlier version and the unchanged parts of the method.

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
project folder → `<project>`, data folder → `<data>`. `MASKED_FILES.tsv` lists every file that differs from its
original by this masking, with the SHA-256 of the original (which is the value that other logs record, e.g. in
`env.txt`, `prereg_sha256.txt` or the script freeze list) and of the copy. The Lean sources and `Statement.lean` are not
masked. `MANIFEST.sha256` lists the SHA-256 of every file of this repository.

The Lean tree `lean/` is byte-identical to the source freeze of the recorded build of this version
(140 files: 137 `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; list in
`logs/L34_prep2/20261201-160840/source_freeze_sha256.txt`, SHA-256 of that file
`73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba`). The record checked at the start and end of every
phase that the source tree was equal to this list (`logs/faz5_L34/20261201-1751/verify_src_*.json`). The 14 scripts
of the record are frozen in `logs/L34_prep2/20261201-160840/scripts_freeze_sha256.txt`
(`f56d6c2758e4901b066ad046b168a8839fc6423d9e2c0b65b418b620587a0fa7`); their copies here are masked where they contain
local paths (see `MASKED_FILES.tsv`).

The development has 137 modules: the root `Goldbach`, which consists of import lines, the 131 modules it imports
directly or indirectly, and five auxiliary pilot modules `lean/Goldbach/Pilot/*.lean`, which import only Mathlib and
are not used in the proof; the root does not import them. The recorded build compiled them separately, and the axiom
scan includes them.

Not included: two exploratory float64 programs (`explore_S1_a0.py`, `explore_S1_leandeps.py`) that were used to choose
the variant of Lemma 7.4 before the rigorous computation; no number of the article comes from them.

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
* Comments refer to internal development stages and records with short names, e.g. "Tur" (round), "M3b", "M7a",
  "Sürüm 1.5" (version of the pre-registration), "critic" (an internal review step). These are references to the
  development records; some of them are in `logs/`, the others are not part of this repository.
* **Module names ending in `Axioms`.** 32 modules of the closure have names ending in `Axioms`
  (e.g. `Goldbach.Axioms`, `Goldbach.Analytic.M7eAxioms`, `Goldbach.Cert.Const44Axioms`). The names are historical:
  these files hold the `#print axioms` checks and meta checks of development stages. They contain no `axiom`
  declarations: the full scan of the recorded build found 0 declarations of kind `axiom` and 0 constants with axioms
  other than `propext`, `Classical.choice`, `Quot.sound` (`logs/faz5_L34/20261201-1751/metrics_check.json`,
  `axscan.summary`; `logs/faz5_L34/20261201-1751/log.txt` line 7 counts the 32 modules).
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
the copies in `big/` are the files that were run. The scripts contain the paths of the original machine (masked) and
are kept as records, not as portable tools.

## Recomputing the hashes printed in the article

```sh
python3 scripts/verify_hashes.py                                   # Statement.lean, and the .olean lists from the recorded per-file list
python3 scripts/verify_hashes.py --packages lean/.lake/packages    # .olean lists from your own `lake exe cache get`
python3 scripts/verify_hashes.py --manifest MANIFEST.sha256        # every file of this repository
```

* `Statement.lean`, complete file: `b63ddde78dfa4bb8c087c2f17edfb4807207888b3cc7927d3ccb4dc640d44843`.
* `Statement.lean` without comments, normalised by rule (R1)–(R5) of the Supplement:
  `ee398ed1e8ce3e4a5fd142131796f35c449bdc922d950ae3b71ec4fa5393432b`
  (`logs/L34_post_info/20261201-200122/metrics.json`, key `m2_statement`).
* Object files of the Mathlib package (8643 `.olean`, paths relative to the package directory):
  `4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585`.
* Object files of all packages (9049 `.olean`, paths relative to `.lake/packages`):
  `9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54`.

For v1.0.0 and v1.0.1 the two `Statement.lean` hashes were `ae3d32a8…9baa17` and `04ccd73d…1eeca0`; the object-file
lists are the same. The list format is defined in the article (Data and code availability) and in the docstring of
`scripts/verify_hashes.py`. The per-file list recorded on the build machine is
`logs/faz5_M8c/20261129-234328/big/packages_olean_sha256.tsv`; the list measured after the build of this version
(`logs/L34_post_info/20261201-200122`, big file not copied) has the same SHA-256
(`4a5f86e8644724141befc71af80c63b007a605d7b8c8a4938b98bd4475134ed9`). Whether `lake exe cache get` on another
platform or at another time gives byte-identical object files has not been tested. The object files of the
development itself depend on the build; those of the recorded Windows build are listed in
`logs/faz5_L34/20261201-1751/olean_build_end.txt` (137 files, one line `hash *path` per file, written by
`scripts/faz5_L34_util.py olean`). The SHA-256 of this list file, printed in the Supplement, is
`985f84d027261c45117d793378edc9c752288da5bceff342dc98b265346424b4`; the lists taken at the start and end of the
kernel replay and of the checks (`olean_lc_*.txt`, `olean_check_*.txt`) are byte-identical to it.

## Running the numerical programs

```sh
python3 -m venv .venv && . .venv/bin/activate        # Windows: py -3.13 -m venv .venv; .venv\Scripts\activate
pip install -r numerics/requirements.txt
```

The programs were run from the original working layout and locate their inputs and outputs relative to it
(`<root>/code/numerics`, `<root>/code/lean`, `<root>/results`). To run them unchanged, recreate that layout:

```sh
mkdir -p work/code work/results/_progress
cp -r numerics work/code/numerics
cp -r lean work/code/lean
cd work
python3 -B code/numerics/C_4d_A6sharp.py --out results/4d_C_A6sharp/rerun --seed 0
```

The exact command of every recorded run is in `logs/<experiment>/<stamp>/command.txt`; `--seed` is recorded only,
the programs are deterministic. `S1_rigorous.py` also writes the SHA-256 of two internal files of the working layout
(`code/notes/S1_iplus_lemma.md`, `state/definitions.md`) into its `env.txt`; they are not part of this repository, so
placeholder files are needed to run it unchanged. `cert_box_iplus.py` starts from the `BoxLemmaU.lean` of the earlier
tree (option `--base`; the file used in the record is `logs/faz5_L34/20261201-1751/big/frozen_BoxLemmaU.lean`, byte-identical to
`lean/Goldbach/Cert/BoxLemmaU.lean` of v1.0.1) and
checks it against `logs/freeze_lean_v8_1/20261130-172855/sources_sha256.txt` (path `results/...` in the working
layout).

| Quantity in the article | Program | Record |
|---|---|---|
| auxiliary constants (Euler products with cut 10^8, c_Λ, c_e, z_0, J_1(0), n_0) | `constants_4d_pre.py`, `n0_split_4d_pre.py` | `logs/4d_pre/20261126-211505`, `logs/4d_pre_n0split/20261126-211804`, `logs/Nplus_update/20261128-003312` |
| Lemma 7.4 with the new split: a₀′, full-precision C ≤ 3.106405699214, conditions C1–C7 | `S1_rigorous.py` (uses `C_4d_A6sharp.py`, `C_4d.py`, `constants_4d_pre.py`, `C_lean_sensitivity.py`) | `logs/S1_rigorous/20261130-165231` |
| shares of the terms of C (leading part, lower-order terms, ζ diagnosis) | `S1_ratios.py` | `logs/S1_ratios/20261130-170758` |
| second program for the new Lemma 7.4 and C | `independent3/S1_isolated.py`, `independent3/compare.py` | `logs/S1_independent/20261130-165856`, `logs/S1_independent_compare/20261130-170034` |
| Lean certificate of a₀′ (`A0I`) and of C ≤ C_A = 311/100 (generated `BoxLemmaU.lean` section and `Compose.lean` block) | `cert_box_iplus.py` | `logs/faz5_L34/20261201-1751/cert` (rerun inside the record; `current_equals_generated`) |
| earlier value C ≤ 4.3483 (v1.0.x, Table of factors) | `C_4d_A6sharp.py` | `logs/4d_C_A6sharp/20261127-153308`, `logs/Nplus_update/20261128-003312/official` |
| earlier second program (C ≤ 4.3482870423) | `independent2/C_isolated.py` | `logs/C_isolated/20261127-181248`, `logs/C_isolated/20261128-004312` |
| further consistency check (v1.0.x) | `independent/C_recheck_A6sharp.py`, `independent/C_recheck.py` | `logs/Nplus_update/20261128-003312` |
| certificate files in `lean/Goldbach/Cert/` (Euler products, ♯-bounds, a_1, E*) | `cert_box_2b.py`, `lean_certs/gen_all.py`, `lean_certs/gen_estar_2c.py` (option `--params 1.3`) | `logs/faz5_const44/20261127-164331` |
| H(e) = 2 + 2/e − e enclosure | `H_e_enclosure.py` | `logs/H_e_enclosure/20261130-131142` |
| small-height range of Input B | `bw_smallT.py`, `bw_smallT_robust.py` | `logs/BW_smallT/20261127-231627`, `logs/BW_smallT_robust/20261127-234439` |
| table values collected from the records (v1.0.x) | `paper_numbers.py`, `paper_numbers_v4.py` | `logs/paper_numbers/20261127-142555`, `logs/paper_numbers_v4/20261127-175110` |
| (D1′) in place of Input A leaves C unchanged | `D1_weaken_impact.py` | `logs/D1_weaken_impact/20261127-231447` |

The certificate files generated in `logs/faz5_const44/20261127-164331` were generated for the tree of v1.0.x; in this
version `BoxLemmaU.lean` and `Compose.lean` carry in addition the sections generated by `cert_box_iplus.py`. The
programs have not been run from this repository's layout.

## Citation

Please cite the article:

Musa Ataş, *A Machine-Checked Explicit Bound for Goldbach Exceptions under GRH* (journal and DOI: TBD).

To cite this archive, use the metadata in `CITATION.cff`.

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* All versions: https://doi.org/10.5281/zenodo.24715111
* Version v1.0.1 (cited by the arXiv version of the article): https://doi.org/10.5281/zenodo.24716898
* Author ORCID: https://orcid.org/0000-0002-9406-0076

## License

Apache License 2.0 (see LICENSE).
