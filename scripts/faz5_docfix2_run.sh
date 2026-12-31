#!/usr/bin/env bash
# Phase 5 docfix2 record driver (<internal> 20261130-1810 C1; see <run>/prereg.md). Comment/doc-string-only edit of
# Goldbach/Statement.lean and Goldbach/StatementBridge.lean ("Theorems 2.1/2.2" -> "Inputs A and B", "from scratch").
# Same method as faz5_M8c_mini_run.sh; sequential, one Lean process at a time:
#   start hashes (sources, .lake/build); comment-stripped sha (rule R1-R5, docfix2_util.py strip);
#   lake build Goldbach.Statement / Goldbach.StatementBridge / Goldbach (root);
#   #print axioms (code/scripts/docfix2_axioms.lean); negative tests (m8c_util.py mkneg, unchanged: P, N1 22/5->21/5,
#   N2 4*10^18->4*10^17); leanchecker -v Goldbach.Statement / Goldbach.StatementBridge; root replay
#   (code/scripts/m8b_root_replay.lean, unchanged); end hashes; metrics vs the freeze manifest.
# Usage: bash code/scripts/faz5_docfix2_run.sh --run <results/faz5_docfix/STAMP> [--seed N]
set -u
SEED=0; RUN=""; EXP=faz5_docfix
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2;;
    --run) RUN="$2"; shift 2;;
    *) echo "unknown arg $1"; exit 2;;
  esac
done
ROOT="<project>"
LEAN="$ROOT/code/lean"
PY="<data>/venv/Scripts/python.exe"
TC="<user-home>/.elan/toolchains/leanprover--lean4---v4.35.0"
LC="$TC/bin/leanchecker.exe"
OLDCOPY="<data>/cache/docfix2/old_v8_1"
FREEZE="$ROOT/results/freeze_lean_v8_1/20261130-164827"
BUILD_DIR="<data>/cache/lean/.lake/build"
case "$RUN" in /*|?:*) ;; *) RUN="$ROOT/$RUN";; esac
[ -f "$RUN/prereg.md" ] && [ -f "$RUN/prereg_sha256.txt" ] || { echo "prereg.md / prereg_sha256.txt missing in $RUN"; exit 2; }
STAMP=$(basename "$RUN")
BIG="<data>/results_big/$EXP/$STAMP"
OUT="$BIG/out"
PROG="$ROOT/results/_progress/$EXP.txt"
LIMIT=${RUN_LIMIT_S:-6900}
export PATH="$HOME/.elan/bin:$PATH"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
mkdir -p "$OUT/neg"
echo "$START" > "$RUN/times_start.txt"
LOG="$RUN/log.txt"
ev() { echo "$(date '+%F %T') $*" >> "$LOG"; }
NSTEPS=15; DONE=0
progress() { # stage status
  local NOW EL ETA PCT
  NOW=$(date +%s); EL=$((NOW - START_S)); PCT=$(( 100 * DONE / NSTEPS )); ETA="-"
  if [ "$DONE" -gt 0 ]; then ETA=$(date -d "@$(( START_S + EL * NSTEPS / DONE ))" '+%Y-%m-%d %H:%M'); fi
  {
    echo "deney: $EXP (docfix2: Statement/StatementBridge doc-string duzeltmesi, critic 20261130-1810 C1)"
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
  (cd "$ROOT" && { find code/lean -path code/lean/.lake -prune -o -type f \( -name '*.lean' -o -name lakefile.toml \
       -o -name lake-manifest.json -o -name lean-toolchain \) -print | sort;
     echo code/scripts/faz5_docfix2_run.sh; echo code/scripts/docfix2_util.py; echo code/scripts/docfix2_axioms.lean;
     echo code/scripts/statement_hash.py; echo code/scripts/runrec.py; echo code/scripts/m8c_util.py;
     echo code/scripts/m8b_root_replay.lean; } | xargs sha256sum)
}
build_hash() { (cd "$BUILD_DIR" && find . -type f | sort | xargs -d '\n' sha256sum) > "$RUN/build_sha256_$1.txt"; }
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
  echo "command: bash code/scripts/faz5_docfix2_run.sh --run $RUN --seed $SEED   ($START)"
  echo "env: RUN_LIMIT_S=$LIMIT"
  echo "steps (each: separate process, sequential; raw outputs in $OUT): see log.txt and calls.txt"
} > "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"
echo "== record start $START" > "$LOG"
: > "$RUN/calls.txt"
progress "baslangic" calisiyor
PSHA=$(sha256sum "$RUN/prereg.md" | cut -d' ' -f1)
if grep -q "$PSHA" "$RUN/prereg_sha256.txt"; then echo "ok $PSHA" > "$RUN/prereg_check.txt"; else echo "mismatch $PSHA" > "$RUN/prereg_check.txt"; fi
{
  echo "--- record start: $(date '+%F %T')"
  (cd "$LEAN" && lean --version); (cd "$LEAN" && lake --version)
  echo "leanchecker: $LC sha256 $(sha256sum "$LC" | cut -d' ' -f1)"
  echo "--- lean-toolchain: $(cat "$LEAN/lean-toolchain")"
  echo "--- manifest (name rev)"
  "$PY" -B "$ROOT/code/scripts/faz5_M6a_manifest.py" "$LEAN/lake-manifest.json"
  echo "--- python"; "$PY" -B --version
  echo "--- prereg.md sha256 at record start: $PSHA"
  echo "--- freeze reference: $FREEZE (build_sha256.txt $(sha256sum "$FREEZE/build_sha256.txt" | cut -d' ' -f1); sources_sha256.txt $(sha256sum "$FREEZE/sources_sha256.txt" | cut -d' ' -f1))"
  echo "--- old copies: $(sha256sum "$OLDCOPY/Statement.lean" "$OLDCOPY/StatementBridge.lean" | tr '\n' ';')"
  echo "--- code hashes: $(cd "$ROOT" && sha256sum code/scripts/faz5_docfix2_run.sh code/scripts/docfix2_util.py code/scripts/docfix2_axioms.lean code/scripts/statement_hash.py code/scripts/runrec.py code/scripts/m8c_util.py code/scripts/m8b_root_replay.lean | tr '\n' ';')"
  echo "--- other lean/lake processes at start: $(tasklist 2>/dev/null | grep -i -E '^(lean|lake|leanchecker)' | wc -l)"
  echo "OS: $(uname -a)"
  echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
  echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
} > "$RUN/env.txt" 2>&1
{ echo "--- record start: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_start.txt"
build_hash start
ev "start hashes written (sources, build)"

RC=0
step() { run_step "$@" || { RC=124; return 1; }; }
{
step strip "$ROOT" "$PY" -B code/scripts/docfix2_util.py strip "$OLDCOPY" "$RUN/strip.json" &&
step build_Statement "$LEAN" lake build Goldbach.Statement &&
step build_StatementBridge "$LEAN" lake build Goldbach.StatementBridge &&
step build_root "$LEAN" lake build Goldbach &&
step axioms "$LEAN" lake env lean ../scripts/docfix2_axioms.lean &&
step mkneg "$ROOT" "$PY" -B code/scripts/m8c_util.py mkneg code/lean/Goldbach/Statement.lean code/lean/Goldbach/StatementBridge.lean "$OUT/neg" &&
step neg_P "$LEAN" lake env lean "$OUT/neg/P.lean" &&
step neg_N1 "$LEAN" lake env lean "$OUT/neg/N1.lean" &&
step neg_N2 "$LEAN" lake env lean "$OUT/neg/N2.lean" &&
step lc_Statement "$LEAN" lake env "$LC" -v Goldbach.Statement &&
step lc_StatementBridge "$LEAN" lake env "$LC" -v Goldbach.StatementBridge &&
step rs_root "$LEAN" lake env lean --run ../scripts/m8b_root_replay.lean Goldbach
}
ev "== steps end rc=$RC"

progress "bitis hashleri" calisiyor
{ echo "--- record end: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_end.txt"
build_hash end
ev "end hashes written"
DONE=$((DONE + 1))
date '+%Y-%m-%d %H:%M:%S' > "$RUN/times_end.txt"

mkdir -p "$RUN/out"
: > "$RUN/big_files.txt"
for f in $(cd "$BIG" && find . -type f | sort); do
  P="$BIG/${f#./}"; SZ=$(stat -c %s "$P")
  echo "$P $SZ $(sha256sum "$P" | cut -d' ' -f1)" >> "$RUN/big_files.txt"
  case "$f" in ./out/neg/*.lean) ;; ./out/*) if [ "$SZ" -lt 2000000 ]; then mkdir -p "$RUN/$(dirname "$f")"; cp "$P" "$RUN/$f"; fi;; esac
done

progress "metrics" calisiyor
"$PY" -B "$ROOT/code/scripts/docfix2_util.py" metrics "$RUN" "$OUT" "$FREEZE" >> "$LOG" 2>&1
MRC=$?
DONE=$((DONE + 1))
ev "== metrics exit=$MRC (0 = all criteria true); record end"
if [ $RC -eq 0 ] && [ $MRC -eq 0 ]; then progress "bitti" "bitti";
elif [ $RC -eq 124 ]; then progress "zaman siniri" "durduruldu (zaman siniri)";
else progress "metrics" "basarisiz rc=$RC metrics=$MRC (ayrinti metrics.json)"; fi
if [ $MRC -ne 0 ] || [ $RC -ne 0 ]; then
  echo "FAILED: rc=$RC metrics_exit=$MRC; see metrics.json criteria and log.txt ($(date '+%F %T'))" > "$RUN/FAILED.txt"
fi
tail -6 "$LOG"
exit $(( RC != 0 ? RC : MRC ))
