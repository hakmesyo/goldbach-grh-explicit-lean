#!/usr/bin/env bash
# Phase 5 M8c record driver (see <run>/prereg.md). Sequential; one Lean process at a time.
#   new modules Goldbach.Statement, Goldbach.StatementBridge, Goldbach.BoxSharpParams (+ root imports):
#   lake build each, lake build root, `lake env lean` elaboration of each new file, mechanical checks
#   (code/scripts/m8c_checks.lean), Statement negative tests (copies outside the library), leanchecker -v per new
#   module + root replay script, leanchecker negative control in a toy project (code/m8c_toy copied to the big-file
#   path), sha256 of all package .olean files (Mathlib provenance), start/end hashes, metrics (code/scripts/m8c_util.py).
# Usage: bash code/scripts/faz5_M8c_run.sh --run <results/faz5_M8c/STAMP> [--seed N] [--exp NAME] [--smoke]
#   --smoke: skip `lake build Goldbach` (root) and the provenance hashing (metrics then fail by design).
set -u
SEED=0; RUN=""; EXP=faz5_M8c; SMOKE=0
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2;;
    --run) RUN="$2"; shift 2;;
    --exp) EXP="$2"; shift 2;;
    --smoke) SMOKE=1; shift;;
    *) echo "unknown arg $1"; exit 2;;
  esac
done
ROOT="<project>"
LEAN="$ROOT/code/lean"
PY="<data>/venv/Scripts/python.exe"
TC="<user-home>/.elan/toolchains/leanprover--lean4---v4.35.0"
LC="$TC/bin/leanchecker.exe"
BUILD_DIR="<data>/cache/lean/.lake/build"
PKG_DIR="<data>/cache/lean/.lake/packages"
LTAR_DIR="<user-home>/.cache/mathlib"
M8B="$ROOT/results/faz5_M8b/20261129-213746"
S11="$ROOT/paper/sections/s11_lean.tex"
[ -f "$RUN/prereg.md" ] && [ -f "$RUN/prereg_sha256.txt" ] || { echo "prereg.md / prereg_sha256.txt missing in $RUN"; exit 2; }
STAMP=$(basename "$RUN")
BIG="<data>/results_big/$EXP/$STAMP"
OUT="$BIG/out"
TOY="<data>/cache/m8c_toy/$EXP-$STAMP"
PROG="$ROOT/results/_progress/$EXP.txt"
LIMIT=${RUN_LIMIT_S:-6900}
export PATH="$HOME/.elan/bin:$PATH"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
mkdir -p "$OUT/neg" "$TOY"
LOG="$RUN/log.txt"
ev() { echo "$(date '+%F %T') $*" >> "$LOG"; }
NSTEPS=25; DONE=0
progress() { # stage status
  local NOW EL ETA PCT
  NOW=$(date +%s); EL=$((NOW - START_S)); PCT=$(( 100 * DONE / NSTEPS )); ETA="-"
  if [ "$DONE" -gt 0 ]; then ETA=$(date -d "@$(( START_S + EL * NSTEPS / DONE ))" '+%Y-%m-%d %H:%M'); fi
  {
    echo "deney: $EXP (Lean M8c: Statement.lean, kopru, kapanis, Box-Sharp, leanchecker negatif kontrol, provenance)"
    echo "kosu klasoru: $RUN"
    echo "asama: $1"
    echo "biten/toplam adim: $DONE/$NSTEPS (%$PCT)"
    echo "baslangic: $START"
    echo "son guncelleme: $(date '+%Y-%m-%d %H:%M:%S') (gecen ${EL}s)"
    echo "TAHMIN bitis (gozlenen hiza gore, kaba): $ETA; ust sinir ${LIMIT}s"
    echo "durum: $2"
  } > "$PROG"
}
tree_hash() {
  (cd "$ROOT" && { echo code/lean/Goldbach.lean; find code/lean/Goldbach -name '*.lean' | sort;
     echo code/lean/lakefile.toml; echo code/lean/lake-manifest.json; echo code/lean/lean-toolchain;
     echo code/scripts/faz5_M8b_check.sh; echo code/scripts/m8b_root_replay.lean; echo code/scripts/m8b_util.py;
     echo code/scripts/mem_sampler.ps1; echo code/scripts/faz5_M8c_run.sh; echo code/scripts/m8c_util.py;
     echo code/scripts/m8c_checks.lean; echo code/scripts/m8c_olean_compare.py; echo code/scripts/m8c_buildhash.sh;
     echo code/scripts/m8c_negtest.py; find code/m8c_toy -type f | sort; echo paper/sections/s11_lean.tex; } | xargs sha256sum)
}
# run_step TAG DIR cmd... : stdout/stderr to $OUT/TAG.{out,err} (CR removed), "TAG exit seconds stderr_bytes" to calls.txt
run_step() {
  local TAG="$1" DIR="$2"; shift 2
  local NOW S E R NERR LEFT
  NOW=$(date +%s)
  if [ $((NOW - START_S + 120)) -gt "$LIMIT" ]; then ev "== time limit before $TAG"; echo "$TAG" > "$RUN/stopped_before.txt"; return 124; fi
  LEFT=$((LIMIT - (NOW - START_S)))
  progress "$TAG" calisiyor
  ev "== step $TAG start: (cd $DIR && $*)"
  S=$(date +%s)
  (cd "$DIR" && timeout "$LEFT" "$@") > "$OUT/$TAG.raw.out" 2> "$OUT/$TAG.raw.err"; R=$?
  E=$(( $(date +%s) - S ))
  tr -d '\r' < "$OUT/$TAG.raw.out" > "$OUT/$TAG.out"; tr -d '\r' < "$OUT/$TAG.raw.err" > "$OUT/$TAG.err"
  rm -f "$OUT/$TAG.raw.out" "$OUT/$TAG.raw.err"
  NERR=$(wc -c < "$OUT/$TAG.err")
  echo "$TAG $R $E $NERR" >> "$RUN/calls.txt"
  ev "== step $TAG exit=$R seconds=$E stderr_bytes=$NERR"
  DONE=$((DONE + 1))
  return 0
}

{
  echo "cwd: $ROOT"
  echo "command: bash code/scripts/faz5_M8c_run.sh --run $RUN --seed $SEED --exp $EXP $([ $SMOKE = 1 ] && echo --smoke)   ($(date '+%F %T'))"
  echo "env: RUN_LIMIT_S=$LIMIT"
  echo "steps (each: separate process, sequential; raw outputs in $OUT): see log.txt and calls.txt"
  echo "memory: powershell -File code/scripts/mem_sampler.ps1 -IntervalMs 2000"
} > "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"
echo "== record start $START (smoke=$SMOKE)" > "$LOG"
: > "$RUN/calls.txt"
progress "baslangic" calisiyor
PSHA=$(sha256sum "$RUN/prereg.md" | cut -d' ' -f1)
if grep -q "$PSHA" "$RUN/prereg_sha256.txt"; then echo "ok $PSHA" > "$RUN/prereg_check.txt"; else echo "mismatch $PSHA" > "$RUN/prereg_check.txt"; fi
{
  echo "--- record start: $(date '+%F %T')"
  (cd "$LEAN" && lean --version); (cd "$LEAN" && lake --version)
  echo "leanchecker: $LC sha256 $(sha256sum "$LC" | cut -d' ' -f1)"
  echo "leanchecker source: $TC/src/lean/LeanChecker.lean sha256 $(sha256sum "$TC/src/lean/LeanChecker.lean" | cut -d' ' -f1)"
  echo "--- lean-toolchain: $(cat "$LEAN/lean-toolchain")"
  echo "--- manifest (name rev)"
  "$PY" -B "$ROOT/code/scripts/faz5_M6a_manifest.py" "$LEAN/lake-manifest.json"
  echo "--- python"; "$PY" -B --version
  echo "--- state/claims.md sha256 at record start (information): $(sha256sum "$ROOT/state/claims.md" | cut -d' ' -f1)"
  echo "--- prereg.md sha256 at record start: $PSHA"
  echo "--- M8b run (reference): $M8B ; build_sha256_end.txt sha256 $(sha256sum "$M8B/build_sha256_end.txt" | cut -d' ' -f1)"
  echo "--- .lake: $(ls -ld "$LEAN/.lake" | sed 's/.* \.lake/.lake/')"
  echo "--- other lean/lake processes at start: $(tasklist 2>/dev/null | grep -i -E '^(lean|lake|leanchecker)' | wc -l)"
  echo "OS: $(uname -a)"
  echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
  echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
  echo "RAM free GB at start: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB,1)" 2>/dev/null | tr -d '\r')"
} > "$RUN/env.txt" 2>&1
{ echo "--- record start: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_start.txt"
head -128 "$LEAN/Goldbach.lean" | sha256sum > "$RUN/root_head128_sha256.txt"
bash "$ROOT/code/scripts/m8c_buildhash.sh" "$RUN" start Goldbach.Statement Goldbach.StatementBridge Goldbach.BoxSharpParams >> "$LOG" 2>&1
ev "start hashes written (sources, build); olean compare start exit=$?"

MEMCSV="$RUN/peak_memory.csv"
powershell -NoProfile -ExecutionPolicy Bypass -File "$(cygpath -w "$ROOT/code/scripts/mem_sampler.ps1")" \
  -Out "$(cygpath -w "$MEMCSV")" -StopFile "$(cygpath -w "$BIG/mem_stop")" -IntervalMs 2000 &
MEMPID=$!

RC=0
step() { run_step "$@" || { RC=124; return 1; }; }
{
step build_Statement "$LEAN" lake build Goldbach.Statement &&
step build_StatementBridge "$LEAN" lake build Goldbach.StatementBridge &&
step build_BoxSharpParams "$LEAN" lake build Goldbach.BoxSharpParams &&
{ if [ $SMOKE = 0 ]; then step build_root "$LEAN" lake build Goldbach; else DONE=$((DONE+1)); true; fi; } &&
step elab_Statement "$LEAN" lake env lean Goldbach/Statement.lean &&
step elab_StatementBridge "$LEAN" lake env lean Goldbach/StatementBridge.lean &&
step elab_BoxSharpParams "$LEAN" lake env lean Goldbach/BoxSharpParams.lean &&
step checks "$LEAN" lake env lean ../scripts/m8c_checks.lean &&
step mkneg "$ROOT" "$PY" -B code/scripts/m8c_util.py mkneg code/lean/Goldbach/Statement.lean code/lean/Goldbach/StatementBridge.lean "$OUT/neg" &&
step neg_P "$LEAN" lake env lean "$OUT/neg/P.lean" &&
step neg_N1 "$LEAN" lake env lean "$OUT/neg/N1.lean" &&
step neg_N2 "$LEAN" lake env lean "$OUT/neg/N2.lean" &&
step lc_Statement "$LEAN" lake env "$LC" -v Goldbach.Statement &&
step lc_StatementBridge "$LEAN" lake env "$LC" -v Goldbach.StatementBridge &&
step lc_BoxSharpParams "$LEAN" lake env "$LC" -v Goldbach.BoxSharpParams &&
step rs_root "$LEAN" lake env lean --run ../scripts/m8b_root_replay.lean Goldbach &&
{ cp -r "$ROOT/code/m8c_toy/." "$TOY/"; ev "toy copied to $TOY"; true; } &&
step toy_build "$TOY" lake build &&
step toy_lc_Bad "$TOY" lake env "$LC" -v M8cToy.Bad &&
step toy_rs_Bad "$TOY" lake env lean --run "$ROOT/code/scripts/m8b_root_replay.lean" M8cToy.Bad &&
step toy_lc_Good "$TOY" lake env "$LC" -v M8cToy.Good &&
step toy_rs_Good "$TOY" lake env lean --run "$ROOT/code/scripts/m8b_root_replay.lean" M8cToy.Good &&
step toy_noskip "$TOY" lake env lean extra/BadNoSkip.lean &&
{ if [ $SMOKE = 0 ]; then step provenance "$ROOT" "$PY" -B code/scripts/m8c_util.py provenance "$PKG_DIR" "$LTAR_DIR" "$BIG/packages_olean_sha256.tsv" "$RUN/provenance_summary.json"; else DONE=$((DONE+1)); true; fi; }
}
ev "== steps end rc=$RC"
touch "$BIG/mem_stop"; wait $MEMPID 2>/dev/null

progress "bitis hashleri" calisiyor
{ echo "--- record end: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_end.txt"
bash "$ROOT/code/scripts/m8c_buildhash.sh" "$RUN" end Goldbach.Statement Goldbach.StatementBridge Goldbach.BoxSharpParams >> "$LOG" 2>&1
ev "end hashes written; olean compare end exit=$?"
DONE=$((DONE + 1))

# small raw outputs are copied into the run folder; every raw output is listed with size and sha256
mkdir -p "$RUN/out"
: > "$RUN/big_files.txt"
for f in $(cd "$BIG" && find . -type f | sort); do
  P="$BIG/${f#./}"; SZ=$(stat -c %s "$P")
  echo "$P $SZ $(sha256sum "$P" | cut -d' ' -f1)" >> "$RUN/big_files.txt"
  case "$f" in ./out/*) if [ "$SZ" -lt 2000000 ]; then mkdir -p "$RUN/$(dirname "$f")"; cp "$P" "$RUN/$f"; fi;; esac
done
echo "(toy project build directory, not copied: $TOY)" >> "$RUN/big_files.txt"

progress "metrics" calisiyor
"$PY" -B "$ROOT/code/scripts/m8c_util.py" metrics "$RUN" "$OUT" "$M8B/sources_sha256_end.txt" "$S11" "$ROOT" >> "$LOG" 2>&1
MRC=$?
DONE=$((DONE + 1))
ev "== metrics exit=$MRC (0 = all criteria true); record end"
if [ $RC -eq 0 ] && [ $MRC -eq 0 ]; then progress "bitti" "bitti";
elif [ $RC -eq 124 ]; then progress "zaman siniri" "durduruldu (zaman siniri)";
else progress "metrics" "basarisiz rc=$RC metrics=$MRC (ayrinti metrics.json)"; fi
tail -8 "$LOG"
exit $(( RC != 0 ? RC : MRC ))
