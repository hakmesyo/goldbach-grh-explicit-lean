#!/usr/bin/env bash
# Phase 5 M8b: kernel replay (leanchecker, toolchain v4.35.0) of the 129 Goldbach modules of the M8a clean build
# (results/faz5_M8a/<STAMP>), see <run>/prereg.md.
#   - 128 closure modules in M8a build_order.txt order: one process each,
#       (cd code/lean && lake env <toolchain>/bin/leanchecker.exe -v <Module>)
#   - root module `Goldbach` last: (cd code/lean && lake env lean --run ../scripts/m8b_root_replay.lean Goldbach)
#     (leanchecker would expand the name `Goldbach` as a prefix to all 129 modules; see m8b_root_replay.lean)
#   - no build: .lake/build is only read. sha256 of the source tree and of every file under .lake/build at record
#     start and end; .lake/packages: files newer than a start marker.
#   - stop (exit 124, resumable with --start K in a new run folder with the same prereg) before a module would start
#     later than LIMIT - 150 s; stop (exit 1) at the first failing module.
# Usage: bash code/scripts/faz5_M8b_check.sh --run <results/faz5_M8b/STAMP> --m8a <results/faz5_M8a/STAMP>
#          [--seed N] [--start K] [--only K1-K2 (smoke: modules K1..K2 only)] [--exp NAME]
set -u
SEED=0; RUN=""; M8A=""; START_K=1; ONLY=""; EXP=faz5_M8b
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2;;
    --run) RUN="$2"; shift 2;;
    --m8a) M8A="$2"; shift 2;;
    --start) START_K="$2"; shift 2;;
    --only) ONLY="$2"; shift 2;;
    --exp) EXP="$2"; shift 2;;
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
[ -f "$RUN/prereg.md" ] && [ -f "$RUN/prereg_sha256.txt" ] || { echo "prereg.md / prereg_sha256.txt missing in $RUN"; exit 2; }
[ -f "$M8A/build_order.txt" ] || { echo "M8a build_order.txt missing"; exit 2; }
PSHA=$(sha256sum "$RUN/prereg.md" | cut -d' ' -f1)
grep -q "$PSHA" "$RUN/prereg_sha256.txt" || { echo "prereg sha mismatch"; exit 2; }
STAMP=$(basename "$RUN")
BIG="<data>/results_big/$EXP/$STAMP"
PROG="$ROOT/results/_progress/$EXP.txt"
LIMIT=${RUN_LIMIT_S:-6900}
export PATH="$HOME/.elan/bin:$PATH"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
mkdir -p "$BIG"
LOG="$RUN/log.txt"
ev() { echo "$(date '+%F %T') $*" >> "$LOG"; }

# module list: 128 closure modules (M8a order) + root
tr -d '\r' < "$M8A/build_order.txt" > "$RUN/module_list.txt"; echo "Goldbach" >> "$RUN/module_list.txt"
NALL=$(wc -l < "$RUN/module_list.txt")
K1=$START_K; K2=$NALL
if [ -n "$ONLY" ]; then K1=${ONLY%-*}; K2=${ONLY#*-}; fi
NRUN=$((K2 - K1 + 1))

progress() { # stage status done
  local NOW EL ETA PCT
  NOW=$(date +%s); EL=$((NOW - START_S)); ETA="-"; PCT=$(( 100 * $3 / NRUN ))
  if [ "$3" -gt 0 ] && [ -n "${L0:-}" ]; then
    ETA=$(date -d "@$(( L0 + (NOW - L0) * NRUN / $3 ))" '+%Y-%m-%d %H:%M')
  fi
  {
    echo "deney: $EXP (leanchecker cekirdek yeniden denetimi, M8a temiz derlemesi)"
    echo "kosu klasoru: $RUN"
    echo "asama: $1"
    echo "biten/toplam (bu kosuda, modul $K1..$K2 / $NALL): $3/$NRUN (%$PCT)"
    echo "baslangic: $START"
    echo "son guncelleme: $(date '+%Y-%m-%d %H:%M:%S') (gecen ${EL}s)"
    echo "TAHMIN bitis (gozlenen hiza gore): $ETA; ust sinir ${LIMIT}s (modul baslatma kesimi LIMIT-150s)"
    echo "durum: $2"
  } > "$PROG"
}

tree_hash() {
  (cd "$ROOT" && { echo code/lean/Goldbach.lean; find code/lean/Goldbach -name '*.lean' | sort;
     echo code/lean/lakefile.toml; echo code/lean/lake-manifest.json; echo code/lean/lean-toolchain;
     echo code/scripts/faz5_M8b_check.sh; echo code/scripts/m8b_root_replay.lean; echo code/scripts/m8b_util.py;
     echo code/scripts/mem_sampler.ps1; } | xargs sha256sum)
}
build_hash() { (cd "$BUILD_DIR" && find . -type f | sort | xargs -d '\n' sha256sum); }

{
  echo "cwd: $ROOT"
  echo "command: bash code/scripts/faz5_M8b_check.sh --run $RUN --m8a $M8A --seed $SEED --start $START_K ${ONLY:+--only $ONLY} --exp $EXP   ($(date '+%F %T'))"
  echo "env: RUN_LIMIT_S=$LIMIT"
  echo "per module k=1..128 (module_list.txt order = M8a build_order.txt): (cd code/lean && lake env $LC -v <Module>)"
  echo "root k=129: (cd code/lean && lake env lean --run ../scripts/m8b_root_replay.lean Goldbach)"
  echo "this run: modules $K1..$K2 of $NALL, sequential, one process per module, no build"
  echo "memory: powershell -File code/scripts/mem_sampler.ps1 -IntervalMs 2000"
} > "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"
echo "== record start $START (modules $K1..$K2 of $NALL)" > "$LOG"
progress "baslangic (env, hash)" calisiyor 0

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
  echo "--- M8a run: $M8A ; build_order.txt sha256 $(sha256sum "$M8A/build_order.txt" | cut -d' ' -f1)"
  echo "--- .lake: $(ls -ld "$LEAN/.lake" | sed 's/.* \.lake/.lake/')"
  echo "--- other lean/lake processes at start: $(tasklist 2>/dev/null | grep -i -E '^(lean|lake|leanchecker)' | wc -l)"
  echo "OS: $(uname -a)"
  echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
  echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
  echo "RAM free GB at start: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB,1)" 2>/dev/null | tr -d '\r')"
} > "$RUN/env.txt" 2>&1
{ echo "--- record start: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_start.txt"
build_hash > "$RUN/build_sha256_start.txt"
touch "$BIG/marker_start"; sleep 2
ev "env + start hashes written; build files: $(wc -l < "$RUN/build_sha256_start.txt")"

# memory sampler
MEMCSV="$RUN/peak_memory.csv"
powershell -NoProfile -ExecutionPolicy Bypass -File "$(cygpath -w "$ROOT/code/scripts/mem_sampler.ps1")" \
  -Out "$(cygpath -w "$MEMCSV")" -StopFile "$(cygpath -w "$BIG/mem_stop")" -IntervalMs 2000 &
MEMPID=$!

: > "$RUN/calls.txt"; : > "$RUN/stdout_all.txt"; : > "$RUN/stderr_all.txt"
L0=$(date +%s); RC=0; DONE=0
for K in $(seq "$K1" "$K2"); do
  M=$(sed -n "${K}p" "$RUN/module_list.txt")
  NOW=$(date +%s)
  if [ $((NOW - START_S + 150)) -gt "$LIMIT" ]; then
    ev "== time limit: stop before k=$K $M (elapsed $((NOW - START_S)) s); resume with --start $K"
    echo "$K" > "$RUN/resume_from.txt"; RC=124; break
  fi
  LEFT=$((LIMIT - (NOW - START_S)))
  progress "k=$K/$NALL $M" calisiyor "$DONE"
  ev "== check k=$K/$NALL $M start"
  S=$(date +%s)
  if [ "$M" = "Goldbach" ]; then
    (cd "$LEAN" && timeout "$LEFT" lake env lean --run ../scripts/m8b_root_replay.lean "$M") > "$BIG/out.txt" 2> "$BIG/err.txt"; R=$?
  else
    (cd "$LEAN" && timeout "$LEFT" lake env "$LC" -v "$M") > "$BIG/out.txt" 2> "$BIG/err.txt"; R=$?
  fi
  E=$(( $(date +%s) - S ))
  tr -d '\r' < "$BIG/out.txt" > "$BIG/out_lf.txt"; tr -d '\r' < "$BIG/err.txt" > "$BIG/err_lf.txt"
  NERR=$(wc -c < "$BIG/err_lf.txt")
  { echo "### k=$K $M exit=$R seconds=$E"; cat "$BIG/out_lf.txt"; } >> "$RUN/stdout_all.txt"
  { echo "### k=$K $M exit=$R stderr_bytes=$NERR"; cat "$BIG/err_lf.txt"; } >> "$RUN/stderr_all.txt"
  echo "$K $M $R $E $NERR" >> "$RUN/calls.txt"
  ev "== check k=$K $M exit=$R seconds=$E stderr_bytes=$NERR stdout: $(tr '\n' '|' < "$BIG/out_lf.txt" | cut -c1-200)"
  DONE=$((DONE + 1))
  if [ "$R" -ne 0 ] || [ "$NERR" -ne 0 ]; then
    ev "== FAILURE at k=$K $M (exit=$R, stderr_bytes=$NERR): stop"; RC=1; break
  fi
done
L1=$(date +%s)
touch "$BIG/mem_stop"; wait $MEMPID 2>/dev/null
[ -f "$MEMCSV.summary.json" ] || ev "memory summary missing"
ev "== loop end rc=$RC done=$DONE seconds=$((L1 - L0))"

progress "bitis hashleri" calisiyor "$DONE"
{ echo "--- record end: $(date '+%F %T')"; tree_hash; } > "$RUN/sources_sha256_end.txt"
build_hash > "$RUN/build_sha256_end.txt"
find "$PKG_DIR" -type f -newer "$BIG/marker_start" > "$BIG/packages_newer_list.txt" 2>/dev/null
find "$BUILD_DIR" -newer "$BIG/marker_start" > "$BIG/build_newer_list.txt" 2>/dev/null
{ echo "packages_newer_files: $(wc -l < "$BIG/packages_newer_list.txt")"; head -50 "$BIG/packages_newer_list.txt";
  echo "build_newer_entries: $(wc -l < "$BIG/build_newer_list.txt")"; head -50 "$BIG/build_newer_list.txt"; } > "$RUN/newer_files.txt"
{ echo "$BIG/packages_newer_list.txt $(stat -c %s "$BIG/packages_newer_list.txt") $(sha256sum "$BIG/packages_newer_list.txt" | cut -d' ' -f1)";
  echo "$BIG/build_newer_list.txt $(stat -c %s "$BIG/build_newer_list.txt") $(sha256sum "$BIG/build_newer_list.txt" | cut -d' ' -f1)";
  echo "(per-module raw stdout/stderr are copied in full into stdout_all.txt / stderr_all.txt of the run folder)"; } > "$RUN/big_files.txt"

progress "metrics" calisiyor "$DONE"
"$PY" -B "$ROOT/code/scripts/m8b_util.py" "$RUN" "$SEED" "$K1" "$K2" "$RC" "$((L1 - L0))" "$(( $(date +%s) - START_S ))" >> "$LOG" 2>&1
MRC=$?
ev "== metrics exit=$MRC (0 = all criteria of this run true); record end"
if [ $RC -eq 0 ] && [ $MRC -eq 0 ]; then progress "bitti" "bitti" "$DONE";
elif [ $RC -eq 124 ]; then progress "zaman siniri" "durduruldu (zaman siniri; devam: --start $(cat "$RUN/resume_from.txt"))" "$DONE";
else progress "check/metrics" "basarisiz rc=$RC metrics=$MRC" "$DONE"; fi
tail -15 "$LOG"
exit $(( RC != 0 ? RC : MRC ))
