# A Machine-Checked Explicit Bound for Goldbach Exceptions under GRH: Lean 4 development and interval-arithmetic programs

This repository accompanies the article by Musa Ataş (Siirt University) on an explicit bound
E(X) ≤ (22/5) X^{1/2} (log X)^3 for every integer X ≥ 4·10^18, under GRH and two cited zero-counting theorems,
where E(X) is the number of even integers n ≤ X that are not sums of two primes.
It contains

* `lean/` — the Lean 4 development. `lean/Goldbach/Statement.lean` is the formal statement (it imports only Mathlib);
  `lean/Goldbach/StatementBridge.lean` proves `Statement.mainTheorem` and `Statement.corollary`;
* `numerics/` — the Python programs (ball interval arithmetic, python-flint/Arb) that evaluate the constant, the second
  program, the generators of the certificate files in `lean/Goldbach/Cert/`, and the enclosure of H(e);
* `scripts/` — the scripts that ran the recorded builds and checks (kernel replay with `leanchecker`, root replay,
  negative tests, hashes), and `scripts/verify_hashes.py`, which recomputes the hashes printed in the article;
* `logs/` — the records of those runs (commands, environment, raw outputs, `metrics.json`).

The article is the reference for what is proved and for the trusted base; this file only says how to rebuild and check.

## Repository, archive and release versions

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* Archived version v1.0.0: https://doi.org/10.5281/zenodo.24715112; all versions: https://doi.org/10.5281/zenodo.24715111
* The paper refers to v1.0.0 (commit `7188e4a66227227b780be2394d67de5ee501ff25`).

**v1.0.1** changes only citation and metadata files: `README.md`, `CITATION.cff`, `.zenodo.json`, `MANIFEST.sha256`,
`.gitignore`, and the new `.gitattributes`. It also adds five log files that the `.gitignore` of v1.0.0 excluded
by mistake (pattern `neg/`), although `MANIFEST.sha256` of v1.0.0 lists them:
`logs/faz5_M8c/20261129-234328/out/neg/{P.lean,N1.lean,N2.lean,mkneg.json}` and
`logs/faz5_docfix/20261130-171929/out/neg/mkneg.json`. The folders `lean/` and `numerics/`, and every other file of
v1.0.0, are byte-identical in v1.0.1. `.gitattributes` (`* -text`) keeps git from changing line endings on checkout,
so that the hashes in `MANIFEST.sha256` and in the article hold in a clone. To check v1.0.0 itself from a git clone
on Windows, clone without line-ending conversion (`git clone -c core.autocrlf=false <repository URL>`, then
`git checkout v1.0.0`); the Zenodo archive of v1.0.0 contains the committed bytes.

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

Local identifiers in the copies are masked: host name → `<host>`, user home → `<user-home>`, user name → `<user>`,
project folder → `<project>`, data folder → `<data>`. `MASKED_FILES.tsv` lists every file that differs from its
original by this masking, with the SHA-256 of the original (which is the value that other logs record, e.g. in
`env.txt`) and of the copy. The Lean sources and `Statement.lean` are not masked and are byte-identical to the
recorded tree. `MANIFEST.sha256` lists the SHA-256 of every file of this repository.

The Lean tree `lean/` is byte-identical to the source tree of the recorded final builds
(140 files: 137 `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; manifest in
`logs/freeze_lean_v8_1/20261130-172855/sources_sha256.txt`). The five files `lean/Goldbach/Pilot/*.lean` are early
pilot files; they are not imported by the root `Goldbach.lean`, are not built by `lake build`, and are not among the
132 modules of the development.

## Building and checking the Lean development

Install elan (https://github.com/leanprover/elan); it installs Lean 4.35.0 from `lean/lean-toolchain`.

### Linux (not run)

```sh
cd lean
lake exe cache get          # Mathlib object files; Mathlib itself is not compiled
lake build                  # builds Goldbach and its 131 imported modules
# axioms of the final theorem and of the two bridge theorems
lake env lean ../scripts/docfix2_axioms.lean
# kernel replay, one process per module (128 modules + Statement, StatementBridge, BoxSharpParams)
LC="$(dirname "$(elan which lean)")/leanchecker"
{ head -n 128 ../logs/faz5_M8b/20261129-213746/module_list.txt | tr -d '\r';
  printf '%s\n' Goldbach.Statement Goldbach.StatementBridge Goldbach.BoxSharpParams; } |
while read -r m; do lake env "$LC" -v "$m" || echo "FAIL $m"; done
# the root module (import lines only) is replayed by a script, since `leanchecker Goldbach` expands the prefix
lake env lean --run ../scripts/m8b_root_replay.lean Goldbach
# negative tests of the bridge
cd ..
python3 -B scripts/m8c_util.py mkneg lean/Goldbach/Statement.lean lean/Goldbach/StatementBridge.lean neg
cd lean
lake env lean ../neg/P.lean    # expected: exit 0 (unchanged statement)
lake env lean ../neg/N1.lean   # expected: exit 1, type mismatch (22 / 5 replaced by 21 / 5)
lake env lean ../neg/N2.lean   # expected: exit 1, type mismatch (4 * 10 ^ 18 replaced by 4 * 10 ^ 17)
```

### Windows (PowerShell; the recorded runs used Git Bash with the same commands)

```powershell
cd lean
lake exe cache get
lake build
lake env lean ..\scripts\docfix2_axioms.lean
$LC = Join-Path (Split-Path (elan which lean)) 'leanchecker.exe'
$mods = @(Get-Content ..\logs\faz5_M8b\20261129-213746\module_list.txt | Select-Object -First 128) +
        @('Goldbach.Statement', 'Goldbach.StatementBridge', 'Goldbach.BoxSharpParams')
foreach ($m in $mods) { lake env $LC -v $m; if ($LASTEXITCODE -ne 0) { "FAIL $m" } }
lake env lean --run ..\scripts\m8b_root_replay.lean Goldbach
cd ..
python -B scripts\m8c_util.py mkneg lean\Goldbach\Statement.lean lean\Goldbach\StatementBridge.lean neg
cd lean
lake env lean ..\neg\P.lean; lake env lean ..\neg\N1.lean; lake env lean ..\neg\N2.lean
```

Expected results, as recorded:

* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `Goldbach.Final.final_theoremA`,
  `StatementBridge.mainTheorem_holds` and `StatementBridge.corollary_holds`
  (`logs/faz5_docfix/20261130-171929/out/axioms.out`);
* every `leanchecker` call exits 0 and prints only `replaying <Module>` (`logs/faz5_M8b/20261129-213746/`,
  `logs/faz5_M8c/20261129-234328/out/lc_*.out`, `logs/faz5_docfix/20261130-171929/out/lc_*.out`);
* the root replay prints `M8B_ROOT parts=1 imports=133 new_constants=0` and `M8B_ROOT_OK Goldbach`;
* `P.lean` compiles, `N1.lean` and `N2.lean` fail with a type mismatch (`logs/faz5_docfix/20261130-171929/out/neg_*.out`).

On the recorded machine the build of the 128 modules and the root without cache took 2418 s, and their replay
4427 s; the peak working set of one `leanchecker` process was about 3.0 GiB. The scripts that ran these steps, with
their exact order and options, are `scripts/faz5_M8a_build.sh` (build without cache), `scripts/faz5_M8b_check.sh`
(replay), `scripts/faz5_M8c_run.sh` and `scripts/faz5_M8c_mini_run.sh` (statement, bridge, parameter equalities,
negative tests, the `debug.skipKernelTC` control), and `scripts/faz5_docfix2_run.sh` (final rebuild of the statement
files and checks). They contain the paths of the original machine (masked) and are kept as records, not as portable
tools.

## Recomputing the hashes printed in the article

```sh
python3 scripts/verify_hashes.py                                   # Statement.lean, and the .olean lists from the recorded per-file list
python3 scripts/verify_hashes.py --packages lean/.lake/packages    # .olean lists from your own `lake exe cache get`
python3 scripts/verify_hashes.py --manifest MANIFEST.sha256        # every file of this repository
```

* `Statement.lean`, complete file: `ae3d32a8535896d23691b9274b841597bd519016d37a5a90bed1bb86059baa17`.
* `Statement.lean` without comments, normalised by rule (R1)–(R5) of the Supplement:
  `04ccd73dbd8d27c5e5eb2bc771abeeea01f77a54adfb02371c289631fa1eeca0`; this is also the hash of the verbatim block of
  the appendix normalised by (R1), (R4), (R5) (`logs/statement_hash/20261130-171242/metrics.json`).
* Object files of the Mathlib package (8643 `.olean`, paths relative to the package directory):
  `4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585`.
* Object files of all packages (9049 `.olean`, paths relative to `.lake/packages`):
  `9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54`.

The list format is defined in the article (Data and code availability) and in the docstring of
`scripts/verify_hashes.py`. The per-file list recorded on the build machine is
`logs/faz5_M8c/20261129-234328/big/packages_olean_sha256.tsv`. Whether `lake exe cache get` on another platform
or at another time gives byte-identical object files has not been tested. The object files of the development
itself depend on the build; those of the recorded Windows build are listed in
`logs/freeze_lean_v8_1/20261130-172855/olean_sha256.txt`.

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
the programs are deterministic. Comments and log messages are partly in Turkish.

| Quantity in the article | Program | Record |
|---|---|---|
| auxiliary constants (Euler products with cut 10^8, c_Λ, c_e, z_0, J_1(0), n_0) | `constants_4d_pre.py`, `n0_split_4d_pre.py` | `logs/4d_pre/20261126-211505`, `logs/4d_pre_n0split/20261126-211804`, `logs/Nplus_update/20261128-003312` |
| full-precision value C ≤ 4.3483 (Table of factors) | `C_4d_A6sharp.py` (uses `C_4d.py`, `constants_4d_pre.py`, `C_lean_sensitivity.py`) | `logs/4d_C_A6sharp/20261127-153308`, `logs/Nplus_update/20261128-003312/official` |
| second program (C ≤ 4.3482870423, relative difference ≈ 2·10^-10) | `independent2/C_isolated.py` | `logs/C_isolated/20261127-181248`, `logs/C_isolated/20261128-004312` |
| further consistency check | `independent/C_recheck_A6sharp.py`, `independent/C_recheck.py` | `logs/Nplus_update/20261128-003312` |
| certificate files in `lean/Goldbach/Cert/` (Euler products, ♯-bounds, a_1, box certificate for a_0, E*), Lean value C ≤ 4.353201093663 | `cert_box_2b.py`, `lean_certs/gen_all.py`, `lean_certs/gen_estar_2c.py` (option `--params 1.3`) | `logs/faz5_const44/20261127-164331` |
| H(e) = 2 + 2/e − e enclosure | `H_e_enclosure.py` | `logs/H_e_enclosure/20261130-131142` |
| small-height range of Input B | `bw_smallT.py`, `bw_smallT_robust.py` | `logs/BW_smallT/20261127-231627`, `logs/BW_smallT_robust/20261127-234439` |
| table values collected from the records | `paper_numbers.py`, `paper_numbers_v4.py` | `logs/paper_numbers/20261127-142555`, `logs/paper_numbers_v4/20261127-175110` |
| (D1′) in place of Input A leaves C unchanged | `D1_weaken_impact.py` | `logs/D1_weaken_impact/20261127-231447` |

The ten certificate files generated in `logs/faz5_const44/20261127-164331` (`BoxLemmaU`, `BoxEstar`, `Primes10k`,
`EulerProducts`, `SharpDefs`, `SharpBounds`, `LemmaUa1`, `Compose`, `EstarForms`, `EstarMono` in
`lean/Goldbach/Cert/`) are byte-identical to the files in `lean/`. Running times on the recorded machine:
`C_4d_A6sharp.py` 214 s, `C_isolated.py` 84 s. The programs have not been run from this repository's layout.

## Citation

Please cite the article:

Musa Ataş, *A Machine-Checked Explicit Bound for Goldbach Exceptions under GRH* (journal and DOI: TBD).

To cite this archive, use the metadata in `CITATION.cff`.

* Repository: https://github.com/hakmesyo/goldbach-grh-explicit-lean
* Archived version v1.0.0 (cited by the article): https://doi.org/10.5281/zenodo.24715112
* All versions: https://doi.org/10.5281/zenodo.24715111
* Author ORCID: https://orcid.org/0000-0002-9406-0076

## License

Apache License 2.0 (see LICENSE).
