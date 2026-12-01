#!/usr/bin/env bash
# Phase 5 M8a record run: clean, cache-less, sequential build (results/faz5_M8a/<STAMP>/prereg.md).
#   0. env.txt: versions, prereg/addendum sha, source tree sha (record start).
#   1. move Goldbach's own build artefacts code/lean/.lake/build -> results_big/faz5_M8a/<STAMP>/old_build (not deleted);
#      .lake/packages (Mathlib etc.) untouched; marker file for criterion (j).
#   2. build order (m8a_util.py topo); one `lake -v --no-cache build <Module>` per module, sequentially, Axioms
#      modules last, then the bare `lake -v --no-cache build` (root). Raw output -> results_big/.../build_log_full.txt.
#   3. declaration dump + Final check (M8pre scripts, unchanged); print_axioms / hypcheck (M7eAxioms call section);
#      forbidden scan (same grep as M8pre); end-of-record source hash; metrics (criteria (a)-(k)).
# No source file is written during the record. Usage:
#   bash code/scripts/faz5_M8a_build.sh --run <results/faz5_M8a/STAMP> --m8pre <results/faz5_M8pre/STAMP> [--seed N]
set -u
SEED=0; RUN=""; PRE=""
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2;;
    --run) RUN="$2"; shift 2;;
    --m8pre) PRE="$2"; shift 2;;
    *) echo "unknown arg $1"; exit 2;;
  esac
done
ROOT="<project>"
LEAN="$ROOT/code/lean"
PY="<data>/venv/Scripts/python.exe"
[ -f "$RUN/prereg.md" ] && [ -f "$RUN/prereg_sha256.txt" ] || { echo "prereg.md / prereg_sha256.txt missing"; exit 2; }
[ -f "$PRE/decl_dump_after.txt" ] || { echo "M8pre run missing"; exit 2; }
STAMP=$(basename "$RUN")
BIG="<data>/results_big/faz5_M8a/$STAMP"
BUILD_DIR="<data>/cache/lean/.lake/build"
PROG="$ROOT/results/_progress/faz5_M8a.txt"
LIMIT=${RUN_LIMIT_S:-6300}
export PATH="$HOME/.elan/bin:$PATH"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
mkdir -p "$BIG"
FULL="$BIG/build_log_full.txt"
LOG="$RUN/log.txt"
ev() { echo "$(date '+%F %T') $*" >> "$LOG"; }

progress() { # stage status done total
  local NOW EL ETA PCT
  NOW=$(date +%s); EL=$((NOW - START_S)); ETA="-"; PCT="-"
  if [ "${4:-0}" -gt 0 ]; then
    PCT=$(( 100 * $3 / $4 ))
    if [ "$3" -gt 0 ] && [ -n "${BSTART:-}" ]; then
      ETA=$(date -d "@$(( BSTART + (NOW - BSTART) * $4 / $3 ))" '+%Y-%m-%d %H:%M')
    fi
  fi
  {
    echo "deney: faz5_M8a (temiz, onbelleksiz, sirali derleme)"
    echo "kosu klasoru: $RUN"
    echo "asama: $1"
    echo "biten/toplam (modul cagrisi): ${3:--}/${4:--} (%$PCT)"
    echo "baslangic: $START"
    echo "son guncelleme: $(date '+%Y-%m-%d %H:%M:%S') (gecen ${EL}s)"
    echo "TAHMIN derleme bitis (gozlenen hiza gore): $ETA; ust sinir derleme ${LIMIT}s, toplam 7200s"
    echo "durum: $2"
  } > "$PROG"
}

tree_hash() {
  (cd "$ROOT" && { echo code/lean/Goldbach.lean; find code/lean/Goldbach -name '*.lean' | sort;
     echo code/lean/lakefile.toml; echo code/lean/lake-manifest.json; echo code/lean/lean-toolchain;
     ls code/scripts/faz5_M8a_*.sh code/scripts/m8a_*.py | sort;
     echo code/scripts/m8pre_decl_dump.lean; echo code/scripts/m8pre_final_check.lean; echo code/scripts/m8pre_util.py;
     echo code/scripts/extract_print_axioms.py; echo code/scripts/faz5_M6a_manifest.py; } | xargs sha256sum)
}
addendum_sha() { if [ -f "$RUN/prereg_addendum.md" ]; then sha256sum "$RUN/prereg_addendum.md" | cut -d' ' -f1; else echo absent; fi; }

{
  echo "cwd: $ROOT"
  echo "command: bash code/scripts/faz5_M8a_build.sh --run $RUN --m8pre $PRE --seed $SEED   ($(date '+%F %T'))"
  echo "step 1: mv $BUILD_DIR $BIG/old_build   (Goldbach build artefacts only; .lake/packages untouched)"
  echo "step 2: (cd code/lean && for M in \$(cat <run>/build_order.txt); do lake -v --no-cache build \$M; done; lake -v --no-cache build)"
  echo "step 3: (cd code/lean && M8PRE_OUT=<run>/decl_dump.txt lake env lean ../scripts/m8pre_decl_dump.lean > <run>/decl_signatures.txt)"
  echo "step 4: (cd code/lean && lake env lean ../scripts/m8pre_final_check.lean > <run>/final_check.txt)"
  echo "step 5: python -B code/scripts/m8a_util.py filterlog / metrics"
} > "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"
echo "== record start $START" > "$LOG"
progress "baslangic (env, kaynak hash)" calisiyor 0 0

{
  echo "--- record start: $(date '+%F %T')"
  (cd "$LEAN" && lean --version); (cd "$LEAN" && lake --version)
  echo "--- lean-toolchain: $(cat "$LEAN/lean-toolchain")"
  echo "--- manifest (name rev)"
  "$PY" -B "$ROOT/code/scripts/faz5_M6a_manifest.py" "$LEAN/lake-manifest.json"
  echo "--- python"
  "$PY" -B --version
  echo "--- state/claims.md sha256 at record start (information): $(sha256sum "$ROOT/state/claims.md" | cut -d' ' -f1)"
  echo "--- prereg.md sha256 at record start: $(sha256sum "$RUN/prereg.md" | cut -d' ' -f1)"
  echo "--- prereg_addendum.md sha256 at record start: $(addendum_sha)"
  echo "--- sha256 (source tree at record start)"
  tree_hash
  echo "--- end source tree"
  echo "--- .lake: $(ls -ld "$LEAN/.lake" | sed 's/.* \.lake/.lake/')"
  echo "--- lake artifact cache dirs: ~/.cache/lake $( [ -e "$HOME/.cache/lake" ] && echo present || echo absent ); LAKE_CACHE_DIR='${LAKE_CACHE_DIR:-}' LAKE_ARTIFACT_CACHE='${LAKE_ARTIFACT_CACHE:-}'"
  echo "--- mathlib build dir: $(find "<data>/cache/lean/.lake/packages/mathlib/.lake/build/lib" -name '*.olean' 2>/dev/null | wc -l) .olean files (untouched)"
  echo "OS: $(uname -a)"
  echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
  echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
  echo "RAM free GB at start: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB,1)" 2>/dev/null | tr -d '\r')"
} > "$RUN/env.txt" 2>&1
ev "env.txt written"

# ---- step 1: move Goldbach build artefacts (not deleted)
progress "Goldbach .lake/build tasiniyor" calisiyor 0 0
{
  echo "source_path: $BUILD_DIR   (code/lean/.lake -> <data>/cache/lean/.lake)"
  echo "target_path: $BIG/old_build"
  if [ -d "$BUILD_DIR" ]; then
    (cd "$BUILD_DIR" && find . -type f -printf '%s %p\n' | sort -k2) > "$BIG/moved_files_list.txt"
    echo "moved_files: $(wc -l < "$BIG/moved_files_list.txt")"
    echo "moved_bytes: $(awk '{s+=$1} END {print s}' "$BIG/moved_files_list.txt")"
    echo "moved_top_level: $(ls "$BUILD_DIR" | tr '\n' ' ')"
    echo "non_goldbach_entries: $(cd "$BUILD_DIR" && find . -mindepth 3 -maxdepth 3 | grep -v -E '^\./(lib/lean|ir)/Goldbach' | tr '\n' ' ')"
    echo "file_list_sha256: $(sha256sum "$BIG/moved_files_list.txt" | cut -d' ' -f1)  ($BIG/moved_files_list.txt: size path)"
    mv "$BUILD_DIR" "$BIG/old_build" && echo "mv: ok $(date '+%F %T')" || echo "mv: FAILED"
  else
    echo "moved_files: 0 (build dir absent before the move)"
  fi
  if [ -e "$BUILD_DIR" ]; then echo "build_dir_after_move: PRESENT"; else echo "build_dir_after_move: absent"; fi
} > "$RUN/moved_build.txt" 2>&1
ev "step 1 done: $(tr '\n' ';' < "$RUN/moved_build.txt" | cut -c1-400)"
grep -q "build_dir_after_move: absent" "$RUN/moved_build.txt" || { ev "build dir still present; abort"; progress "tasima" "basarisiz: .lake/build tasinamadi" 0 0; exit 3; }
touch "$BIG/marker_before_build"; sleep 2

# ---- step 2: sequential build
"$PY" -B "$ROOT/code/scripts/m8a_util.py" topo "$LEAN" "$RUN/build_order.txt" "$RUN/outside_closure.txt" >> "$LOG" 2>&1
NMOD=$(wc -l < "$RUN/build_order.txt"); NTOT=$((NMOD + 1))
ev "build order: $NMOD modules + root"
: > "$RUN/calls.txt"; : > "$FULL"
B0=$(date +%s); BSTART=$B0
(
  cd "$LEAN"
  for M in $(tr -d '\r' < "$RUN/build_order.txt"); do
    S=$(date +%s)
    echo "== lake build $M start $(date '+%F %T')"
    LEFT=$((LIMIT - (S - B0)))
    [ $LEFT -le 0 ] && { echo "== time limit reached before $M"; exit 124; }
    timeout $LEFT lake -v --no-cache build "$M"; R=$?
    echo "$M $R $(( $(date +%s) - S ))" >> "$RUN/calls.txt"
    [ $R -ne 0 ] && { echo "== lake build $M exit=$R"; exit $R; }
    echo "== lake build $M done seconds=$(( $(date +%s) - S ))"
  done
  S=$(date +%s)
  echo "== lake build (root target Goldbach) start $(date '+%F %T')"
  LEFT=$((LIMIT - (S - B0)))
  [ $LEFT -le 0 ] && { echo "== time limit reached before root"; exit 124; }
  timeout $LEFT lake -v --no-cache build; R=$?
  echo "ROOT $R $(( $(date +%s) - S ))" >> "$RUN/calls.txt"
  [ $R -ne 0 ] && { echo "== lake build (root) exit=$R"; exit $R; }
  echo "== lake build (root target Goldbach) done seconds=$(( $(date +%s) - S ))"
) >> "$FULL" 2>&1 &
PID=$!
while kill -0 $PID 2>/dev/null; do
  ND=$(wc -l < "$RUN/calls.txt")
  LASTM=$(grep -E '^== lake build .* start' "$FULL" | tail -1 | cut -c1-120)
  progress "lake build (sirali; son: $LASTM)" calisiyor "$ND" "$NTOT"
  sleep 30
done
wait $PID; RC=$?
B1=$(date +%s)
ev "== build exit=$RC seconds=$((B1-B0)) calls=$(wc -l < "$RUN/calls.txt")/$NTOT"
progress "paket taramasi (.lake/packages, marker'dan yeni dosya)" calisiyor "$(wc -l < "$RUN/calls.txt")" "$NTOT"
find "<data>/cache/lean/.lake/packages" -type f -newer "$BIG/marker_before_build" > "$BIG/packages_newer_list.txt" 2>/dev/null
NEWER=$(wc -l < "$BIG/packages_newer_list.txt")
{ echo "newer_files: $NEWER   (files under .lake/packages newer than $BIG/marker_before_build; $(date '+%F %T'))";
  head -50 "$BIG/packages_newer_list.txt"; } > "$RUN/packages_newer.txt"

progress "log suzme, aksiyom cikarimi" calisiyor "$(wc -l < "$RUN/calls.txt")" "$NTOT"
"$PY" -B "$ROOT/code/scripts/m8a_util.py" filterlog "$FULL" "$RUN/build_log.txt" "$RUN/build_order.txt" >> "$LOG" 2>&1
"$PY" -B "$ROOT/code/scripts/extract_print_axioms.py" "$FULL" \
  "== lake build Goldbach.Analytic.M7eAxioms start" "== lake build Goldbach.Analytic.M7eAxioms done" "$RUN/print_axioms.txt" >> "$LOG" 2>&1
sed -n '/== lake build Goldbach.Analytic.M7eAxioms start/,/== lake build Goldbach.Analytic.M7eAxioms done/p' "$FULL" | grep -E "HYPCHECK|DEEPCHECK|ALLBMOR|COE instCoe|STMTEQ|BRIDGE_TYPE|BINDERS|TYPECONST|PKCHECK|HYPS " > "$RUN/hypcheck.txt"
[ $RC -ne 0 ] && tail -200 "$FULL" > "$RUN/build_error.txt"

if [ $RC -eq 0 ]; then
  progress "bildirim dokumu + Final denetimi" calisiyor "$NTOT" "$NTOT"
  (cd "$LEAN" && M8PRE_OUT="$RUN/decl_dump.txt" timeout 1800 lake env lean ../scripts/m8pre_decl_dump.lean) > "$RUN/decl_signatures.txt" 2>&1
  ev "== decl dump exit=$?"
  (cd "$LEAN" && timeout 1800 lake env lean ../scripts/m8pre_final_check.lean) > "$RUN/final_check.txt" 2>&1
  ev "== final check exit=$?"
  diff "$PRE/decl_dump_after.txt" "$RUN/decl_dump.txt" > "$RUN/diff_decl_dump.txt" 2>&1
  diff "$PRE/decl_signatures_after.txt" "$RUN/decl_signatures.txt" > "$RUN/diff_signatures.txt" 2>&1
  diff "$PRE/final_check.txt" "$RUN/final_check.txt" > "$RUN/diff_final_check.txt" 2>&1
  diff "$PRE/print_axioms.txt" "$RUN/print_axioms.txt" > "$RUN/diff_print_axioms.txt" 2>&1
  diff "$PRE/hypcheck.txt" "$RUN/hypcheck.txt" > "$RUN/diff_hypcheck.txt" 2>&1
fi
(cd "$LEAN" && grep -n -E "\bsorry\b|\badmit\b|native_decide|^\s*(private\s+|protected\s+)?axiom\b|set_option[[:space:]]+debug\.skipKernelTC|\bimplemented_by\b|\bextern\b|\bunsafe\b|skipKernelTC|debug\." Goldbach.lean $(find Goldbach -name '*.lean' | sort)) > "$RUN/forbidden_scan.txt" 2>&1

{ echo "$FULL $(stat -c %s "$FULL") $(sha256sum "$FULL" | cut -d' ' -f1)";
  echo "$BIG/moved_files_list.txt $(stat -c %s "$BIG/moved_files_list.txt" 2>/dev/null) $(sha256sum "$BIG/moved_files_list.txt" 2>/dev/null | cut -d' ' -f1)";
  echo "$BIG/old_build (directory; moved Goldbach build artefacts, see moved_build.txt) $(du -sb "$BIG/old_build" 2>/dev/null | cut -f1) -"; } > "$RUN/big_files.txt"

# end-of-record source hash (criterion (i))
{ echo "--- record end: $(date '+%F %T')"; echo "--- prereg_addendum.md sha256 at record end: $(addendum_sha)"; tree_hash; } > "$RUN/sources_sha256_end.txt"

progress "metrics" calisiyor "$NTOT" "$NTOT"
"$PY" -B "$ROOT/code/scripts/m8a_util.py" metrics "$RUN" "$FULL" "$PRE" "$LEAN" "$RUN/build_order.txt" "$SEED" "$((B1-B0))" "$(( $(date +%s) - START_S ))" "$RUN/calls.txt" >> "$LOG" 2>&1
MRC=$?
ev "== metrics exit=$MRC (0 = all_success_criteria); record end"
tail -20 "$LOG"
if [ $RC -eq 0 ] && [ $MRC -eq 0 ]; then progress "bitti" "bitti" "$NTOT" "$NTOT"; else progress "build/metrics" "basarisiz build=$RC metrics=$MRC (124 = zaman siniri)" "$(wc -l < "$RUN/calls.txt")" "$NTOT"; fi
echo "$RUN"
exit $(( RC != 0 ? RC : MRC ))
