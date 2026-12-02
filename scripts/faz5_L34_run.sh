#!/usr/bin/env bash
# faz5_L34: gonderim oncesi son temiz derleme + leanchecker + olcumler (C_A = 311/100). On kayit: definitions.md
# Surum 1.5d (1.5b/1.5c ile), reviews/20261201-1600-critic.md L34 brief'i, <run>/prereg.md (+ ekler).
# Sirali; ayni anda tek Lean sureci (14 GB RAM). Fazlar ayri cagrilardir (her biri <= RUN_LIMIT_S saniye):
#   dry   : kuru sinama (1.5d dort madde + 1.5b dort d' sinamasi + ekler) -> <run>/dry_test.txt (prereg gerekmez)
#   build : (kosu 1) M8a protokolu: .lake/build tasinir (silinmez), her modul ayri `lake -v --no-cache build <M>`,
#           kok kapanisi topolojik sirada, sonra kok, sonra kapanis disi moduller; bellek ornekleme; .olean sha listesi
#   lc    : (kosu 2) leanchecker -v her modul (ayri surec) + kok betigi (m8b_root_replay.lean); .olean sha bas/son
#   check : (kosu 3) uretici yeniden kosusu (h), denetim dosyasi (f' Expr.eqv, j', e, tam aksiyom taramasi, d'(ii)),
#           negatif testler (P, N1, N2a, N2b, CA311, CA310); .olean sha bas/son
#   final : betik/kaynak sha (metrics oncesi), metrics_<faz>.json, final --pre (metrics_final_pre.json; FAILED yazmaz),
#           betik/kaynak sha (metrics SONRASI), final (metrics.json; olcut false ise FAILED.txt'ye EKLER)
# Her fazin basinda ve sonunda kaynak agaci SRC_FREEZE ile, betikler SCRIPTS_FREEZE ile karsilastirilir (olcut).
# Hazirlik-2 (definitions.md Surum 1.5f): faz basinda prereg/kaynak/betik tutmazsa faz calismaz (exit 4, FAILED.txt'ye
# satir); bir faz ayni kosu klasorunde bir kez calisir (phase_started_<faz>.txt); tekrar yeni damga ya da <run>/attemptN/.
# Kullanim (proje kokunden): bash code/scripts/faz5_L34_run.sh --run <results/faz5_L34/STAMP> --phase <faz> [--seed N]
set -u
SEED=0; RUN=""; PHASE=""; EXP=faz5_L34
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2;;
    --run) RUN="$2"; shift 2;;
    --phase) PHASE="$2"; shift 2;;
    *) echo "unknown arg $1"; exit 2;;
  esac
done
ROOT="<project>"
LEAN="$ROOT/code/lean"
PY="<data>/venv/Scripts/python.exe"
UTIL="$ROOT/code/scripts/faz5_L34_util.py"
TC="<user-home>/.elan/toolchains/leanprover--lean4---v4.35.0"
LC="$TC/bin/leanchecker.exe"
BUILD_DIR="<data>/cache/lean/.lake/build"
PKG_DIR="<data>/cache/lean/.lake/packages"
case "$RUN" in /*|?:*) ;; *) RUN="$ROOT/$RUN";; esac
case "$PHASE" in
  dry) NSTEPS=20;; build) NSTEPS=0;; lc) NSTEPS=0;; check) NSTEPS=11;; final) NSTEPS=3;;
  *) echo "unknown phase $PHASE"; exit 2;;
esac
# paths derived from the run folder relative to results/ (works for <exp>/<stamp> and <exp>/<stamp>/attemptN)
REL="${RUN#$ROOT/results/}"
[ "$REL" = "$RUN" ] && { echo "run folder must be under $ROOT/results/"; exit 2; }
EXPDIR="${REL%%/*}"
BIG="<data>/results_big/$REL"
OUT="$BIG/out"
PROG="$ROOT/results/_progress/$EXPDIR.txt"
LIMIT=${RUN_LIMIT_S:-6900}
export PATH="$HOME/.elan/bin:$PATH"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
# evidence protection (definitions.md Surum 1.5f; critic 1700 Soru 5): a phase runs at most once per run folder; a repeat
# goes to a new stamp or to <run>/attemptN/ (a complete new run folder). Nothing in an existing run folder is overwritten.
if [ -e "$RUN/phase_started_$PHASE.txt" ]; then
  echo "phase $PHASE already started in $RUN ($(cat "$RUN/phase_started_$PHASE.txt")); use a new stamp or $RUN/attemptN/"; exit 2
fi
mkdir -p "$OUT" "$RUN"
echo "$START" > "$RUN/phase_started_$PHASE.txt"
LOG="$RUN/log.txt"
ev() { echo "$(date '+%F %T') [$PHASE] $*" >> "$LOG"; }
if [ "$PHASE" != dry ]; then
  [ -f "$RUN/prereg.md" ] && [ -f "$RUN/prereg_sha256.txt" ] || { echo "prereg.md / prereg_sha256.txt missing in $RUN";
    echo "FAILED: phase $PHASE early exit: prereg.md / prereg_sha256.txt missing ($START)" >> "$RUN/FAILED.txt"; exit 4; }
fi
DONE=0; STAGE="baslangic"
progress() { # status
  local NOW EL ETA PCT
  NOW=$(date +%s); EL=$((NOW - START_S)); ETA="-"; PCT="-"
  if [ "$NSTEPS" -gt 0 ]; then
    PCT=$(( 100 * DONE / NSTEPS ))
    if [ "$DONE" -gt 0 ]; then ETA=$(date -d "@$(( START_S + EL * NSTEPS / DONE ))" '+%Y-%m-%d %H:%M'); fi
  fi
  {
    echo "deney: $EXP / $EXPDIR (C_A = 311/100; temiz derleme + leanchecker + olcumler)"
    echo "kosu klasoru: $RUN"
    echo "faz: $PHASE (sira: [dry], build, lc, check, final)"
    echo "asama: $STAGE"
    echo "biten/toplam (bu faz): $DONE/$NSTEPS (%$PCT)"
    echo "faz baslangici: $START"
    echo "son guncelleme: $(date '+%Y-%m-%d %H:%M:%S') (gecen ${EL}s)"
    echo "TAHMIN faz bitisi (gozlenen hiza gore, kaba): $ETA; ust sinir ${LIMIT}s"
    echo "durum: $1"
    [ -f "$RUN/phases_done.txt" ] && echo "biten fazlar: $(tr '\n' ' ' < "$RUN/phases_done.txt")"
  } > "$PROG"
}
# bounded refresher of the progress file (stops at phase end, on the stop file, or after LIMIT+600 s)
REFSTOP="$BIG/progress_stop_$PHASE"; rm -f "$REFSTOP"
( END=$((START_S + LIMIT + 600))
  while [ ! -f "$REFSTOP" ] && [ "$(date +%s)" -lt "$END" ]; do
    sleep 60
    [ -f "$REFSTOP" ] && break
    if [ -f "$BIG/stage_$PHASE.txt" ]; then
      read -r D N S < "$BIG/stage_$PHASE.txt"
      DONE=$D; NSTEPS=$N; STAGE="$S"; progress calisiyor
    fi
  done ) &
REFPID=$!
MEMSTOP="$BIG/mem_stop_$PHASE"; rm -f "$MEMSTOP"   # control file in results_big (critic 1700 Soru 5)
cleanup() { touch "$REFSTOP" "$MEMSTOP"; kill $REFPID 2>/dev/null; }
trap cleanup EXIT
stage() { STAGE="$1"; echo "$DONE $NSTEPS $1" > "$BIG/stage_$PHASE.txt"; progress calisiyor; }
verify() { # kind label -> exit code of the comparison (0 = equal); recorded in verify_<kind>_<label>.json
  "$PY" -B "$UTIL" verify "$1" "$RUN" "$2" >> "$LOG" 2>&1; local R=$?; ev "== verify $1 $2 exit=$R"; return $R
}
fail_early() { # reason: phase start check failed -> the phase does not run (definitions.md Surum 1.5f, critic 1700 K2)
  ev "== EARLY EXIT: $1"
  echo "FAILED: phase $PHASE early exit: $1 ($(date '+%F %T'))" >> "$RUN/FAILED.txt"
  STAGE="faz $PHASE"; progress "basarisiz: erken cikis ($1)"; exit 4
}
start_checks() { # label: prereg, sources, scripts at phase start
  "$PY" -B "$UTIL" prereg "$RUN" >> "$LOG" 2>&1 || fail_early "prereg check"
  verify src "$1" || fail_early "sources differ from SRC_FREEZE"
  verify scripts "$1" || fail_early "scripts differ from SCRIPTS_FREEZE"
}
run_step() { # tag dir cmd... -> $OUT/<tag>.out/.err, <run>/<phase>_calls.txt
  local TAG="$1" DIR="$2"; shift 2
  local NOW S E R NERR LEFT
  NOW=$(date +%s)
  if [ $((NOW - START_S + 120)) -gt "$LIMIT" ]; then ev "== time limit before $TAG"; echo "$PHASE $TAG" >> "$RUN/stopped_before.txt"; return 124; fi
  LEFT=$((LIMIT - (NOW - START_S)))
  stage "$TAG"
  ev "== step $TAG start: (cd $DIR && $*)"
  S=$(date +%s)
  (cd "$DIR" && timeout "$LEFT" "$@") > "$OUT/$TAG.raw.out" 2> "$OUT/$TAG.raw.err"; R=$?
  E=$(( $(date +%s) - S ))
  tr -d '\r' < "$OUT/$TAG.raw.out" > "$OUT/$TAG.out"; tr -d '\r' < "$OUT/$TAG.raw.err" > "$OUT/$TAG.err"
  rm -f "$OUT/$TAG.raw.out" "$OUT/$TAG.raw.err"
  NERR=$(wc -c < "$OUT/$TAG.err")
  echo "$TAG $R $E $NERR" >> "$RUN/${PHASE}_calls.txt"
  ev "== step $TAG exit=$R seconds=$E stderr_bytes=$NERR"
  DONE=$((DONE + 1))
  return 0
}
mem_start() { # label
  powershell -NoProfile -ExecutionPolicy Bypass -File "$(cygpath -w "$ROOT/code/scripts/mem_sampler.ps1")" \
    -Out "$(cygpath -w "$RUN/peak_memory_$1.csv")" -StopFile "$(cygpath -w "$MEMSTOP")" -IntervalMs 2000 &
  MEMPID=$!
}
mem_stop() { touch "$MEMSTOP"; sleep 5; wait "$MEMPID" 2>/dev/null; }
envinfo() {
  {
    echo "--- phase $PHASE start: $(date '+%F %T')"
    (cd "$LEAN" && lean --version); (cd "$LEAN" && lake --version)
    echo "leanchecker: $LC sha256 $(sha256sum "$LC" | cut -d' ' -f1)"
    echo "--- lean-toolchain: $(cat "$LEAN/lean-toolchain")"
    echo "--- manifest (name rev)"; "$PY" -B "$ROOT/code/scripts/faz5_M6a_manifest.py" "$LEAN/lake-manifest.json"
    echo "--- python"; "$PY" -B --version
    echo "--- prereg.md sha256: $(sha256sum "$RUN/prereg.md" 2>/dev/null | cut -d' ' -f1)"
    echo "--- state/claims.md sha256 (information): $(sha256sum "$ROOT/state/claims.md" | cut -d' ' -f1)"
    echo "--- scripts (sha256):"; (cd "$ROOT" && sha256sum code/scripts/faz5_L34_run.sh code/scripts/faz5_L34_util.py \
       code/scripts/faz5_L34_check_body.lean code/scripts/m8b_root_replay.lean code/scripts/m8a_util.py \
       code/scripts/L34_prep_util.py code/scripts/faz5_iplus2_util.py)
    echo "--- other lean/lake processes: $(tasklist 2>/dev/null | grep -i -E '^(lean|lake|leanchecker)' | wc -l)"
    echo "OS: $(uname -a)"
    echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
    echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
    echo "RAM free GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB,1)" 2>/dev/null | tr -d '\r')"
  } >> "$RUN/env.txt" 2>&1
}

echo "== phase $PHASE start $START" >> "$LOG"
{ echo "--- phase $PHASE: cwd: $ROOT"
  echo "command: bash code/scripts/faz5_L34_run.sh --run $RUN --phase $PHASE --seed $SEED   ($START)"
  echo "env: RUN_LIMIT_S=$LIMIT; raw outputs in $BIG; see log.txt and ${PHASE}_calls.txt"; } >> "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"
progress calisiyor
RC=0
step() { run_step "$@" || { RC=124; return 1; }; }

# ------------------------------------------------------------------------------------------------ dry
if [ "$PHASE" = dry ]; then
  D="$BIG/dry"; mkdir -p "$D"
  envinfo
  step drytok "$ROOT" "$PY" -B "$UTIL" drytok "$RUN/dry_tok.json"
  # Surum 1.5f: (b) real tree / synthetic trees, final synthetic run folders (python)
  step drysynth "$ROOT" "$PY" -B "$UTIL" drysynth "$D/synth" "$D/drysynth.json"
  cp "$D/drysynth.json" "$RUN/dry_synth.json"
  for M in dry_eqv dry_ax_clean dry_ax_sorry dry_ax_axiom dry_pilot; do
    step "mk_$M" "$ROOT" "$PY" -B "$UTIL" mkcheck "$M" "$D/$M.lean" "$D/$M.json"
    step "$M" "$LEAN" lake env lean "$D/$M.lean"
    cp "$OUT/$M.out" "$D/$M.out"
  done
  # (iv) lake build of a module that deliberately contains sorry, in a temporary package outside the project tree
  P="$D/sorry_pkg"; mkdir -p "$P"
  printf 'name = "L34SorryDry"\ndefaultTargets = ["L34SorryDry"]\n\n[[lean_lib]]\nname = "L34SorryDry"\n' > "$P/lakefile.toml"
  cp "$LEAN/lean-toolchain" "$P/lean-toolchain"
  printf 'theorem l34_dry_sorry : (1 : Nat) = 1 := by\n  sorry\n' > "$P/L34SorryDry.lean"
  (cd "$P" && sha256sum lakefile.toml lean-toolchain L34SorryDry.lean) > "$D/sorry_pkg_sources_sha256.txt"
  step lake_sorry "$P" lake build
  cat "$OUT/lake_sorry.out" "$OUT/lake_sorry.err" > "$D/lake_sorry.out"
  rm -rf "$P"   # temporary package (created above by this script) removed; its sources' sha are kept
  ev "temporary package removed: $( [ -e "$P" ] && echo NO || echo yes )"
  # extra: negative-test mechanism on the current tree
  step mkneg "$ROOT" "$PY" -B "$UTIL" mkneg "$D/neg"
  for V in P N1 N2a N2b CA311 CA310; do
    step "neg_$V" "$LEAN" lake env lean "$D/neg/$V.lean"
    cp "$OUT/neg_$V.out" "$D/neg_$V.out"
  done
  grep -E '^neg_' "$RUN/dry_calls.txt" > "$D/neg_calls.txt"
  "$PY" -B "$UTIL" drylean "$D" "$RUN/dry_tok.json" "$D/lake_sorry.out" "$RUN/dry_test.txt" "$RUN/dry_test.json" >> "$LOG" 2>&1
  DRC=$?; ev "== drylean exit=$DRC"; [ $DRC -ne 0 ] && RC=3
fi

# ------------------------------------------------------------------------------------------------ build
if [ "$PHASE" = build ]; then
  start_checks build_start
  envinfo
  stage "derleme ciktilarinin sha listesi (tasima oncesi)"
  (cd "$BUILD_DIR" 2>/dev/null && find . -type f | sort | xargs -d '\n' sha256sum) > "$BIG/pre_move_build_sha256.txt"
  {
    echo "LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-<unset>}"
    echo "LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-<unset>}"
    echo "LAKE_NO_CACHE=${LAKE_NO_CACHE:-<unset>}"
    echo "~/.cache/lake: $( [ -e "$HOME/.cache/lake" ] && echo present || echo absent )"
    echo "enableArtifactCache_in_lakefile: $(grep -q -i enableArtifactCache "$LEAN/lakefile.toml" && echo yes || echo no)"
    echo "lake --help mentions --no-cache: $(cd "$LEAN" && lake --help 2>&1 | grep -c -- --no-cache)"
  } > "$RUN/cache_state.txt"
  stage "Goldbach .lake/build tasiniyor (silinmez)"
  {
    echo "source_path: $BUILD_DIR"; echo "target_path: $BIG/old_build"
    if [ -d "$BUILD_DIR" ]; then
      (cd "$BUILD_DIR" && find . -type f -printf '%s %p\n' | sort -k2) > "$BIG/moved_files_list.txt"
      echo "moved_files: $(wc -l < "$BIG/moved_files_list.txt")"
      echo "moved_bytes: $(awk '{s+=$1} END {print s}' "$BIG/moved_files_list.txt")"
      echo "pre_move_sha_list: $BIG/pre_move_build_sha256.txt sha256 $(sha256sum "$BIG/pre_move_build_sha256.txt" | cut -d' ' -f1)"
      mv "$BUILD_DIR" "$BIG/old_build" && echo "mv: ok $(date '+%F %T')" || echo "mv: FAILED"
    else
      echo "moved_files: 0 (build dir absent before the move)"
    fi
    if [ -e "$BUILD_DIR" ]; then echo "build_dir_after_move: PRESENT"; else echo "build_dir_after_move: absent"; fi
  } > "$RUN/moved_build.txt" 2>&1
  grep -q "build_dir_after_move: absent" "$RUN/moved_build.txt" || { ev "build dir still present; abort"; progress "basarisiz: .lake/build tasinamadi"; exit 3; }
  touch "$BIG/marker_before_build"; sleep 2
  "$PY" -B "$UTIL" topo "$RUN" >> "$LOG" 2>&1
  NMOD=$(grep -c . "$RUN/build_order.txt"); NOUT=$(grep -c . "$RUN/outside_order.txt"); NSTEPS=$((NMOD + 1 + NOUT))
  FULL="$BIG/build_log_full.txt"; : > "$FULL"; : > "$RUN/calls.txt"
  mem_start build
  B0=$(date +%s)
  for M in $(tr -d '\r' < "$RUN/build_order.txt") ROOT $(tr -d '\r' < "$RUN/outside_order.txt"); do
    S=$(date +%s); LEFT=$((LIMIT - (S - START_S)))
    [ $LEFT -le 60 ] && { ev "== time limit before $M"; echo "build $M" >> "$RUN/stopped_before.txt"; RC=124; break; }
    stage "lake build $M"
    if [ "$M" = ROOT ]; then
      echo "== lake build (root target Goldbach) start $(date '+%F %T')" >> "$FULL"
      (cd "$LEAN" && timeout $LEFT lake -v --no-cache build) >> "$FULL" 2>&1; R=$?
      echo "== lake build (root target Goldbach) done exit=$R seconds=$(( $(date +%s) - S ))" >> "$FULL"
    else
      echo "== lake build $M start $(date '+%F %T')" >> "$FULL"
      (cd "$LEAN" && timeout $LEFT lake -v --no-cache build "$M") >> "$FULL" 2>&1; R=$?
      echo "== lake build $M done exit=$R seconds=$(( $(date +%s) - S ))" >> "$FULL"
    fi
    echo "$M $R $(( $(date +%s) - S ))" >> "$RUN/calls.txt"
    DONE=$((DONE + 1))
    if [ $R -ne 0 ]; then ev "== lake build $M exit=$R"; RC=$R; break; fi
  done
  B1=$(date +%s); echo $((B1 - B0)) > "$RUN/build_seconds.txt"
  mem_stop
  ev "== build rc=$RC seconds=$((B1 - B0)) calls=$(wc -l < "$RUN/calls.txt")/$NSTEPS"
  stage "paket taramasi, .olean listesi, log suzme"
  find "$PKG_DIR" -type f -newer "$BIG/marker_before_build" > "$BIG/packages_newer_list.txt" 2>/dev/null
  { echo "newer_files: $(wc -l < "$BIG/packages_newer_list.txt")   ($(date '+%F %T'))"; head -50 "$BIG/packages_newer_list.txt"; } > "$RUN/packages_newer.txt"
  "$PY" -B "$UTIL" olean "$RUN/olean_build_end.txt" >> "$LOG" 2>&1
  (cd "$BUILD_DIR" && find . -type f | sort | xargs -d '\n' sha256sum) > "$BIG/build_sha256_end.txt"
  "$PY" -B "$ROOT/code/scripts/m8a_util.py" filterlog "$FULL" "$RUN/build_log.txt" "$RUN/build_order.txt" >> "$LOG" 2>&1
  [ $RC -ne 0 ] && tail -200 "$FULL" > "$RUN/build_error.txt"
  verify src build_end; verify scripts build_end
fi

# ------------------------------------------------------------------------------------------------ lc
if [ "$PHASE" = lc ]; then
  start_checks lc_start
  envinfo
  "$PY" -B "$UTIL" olean "$RUN/olean_lc_start.txt" >> "$LOG" 2>&1
  { tr -d '\r' < "$RUN/build_order.txt"; tr -d '\r' < "$RUN/outside_order.txt"; echo Goldbach; } | grep . > "$RUN/lc_module_list.txt"
  NSTEPS=$(wc -l < "$RUN/lc_module_list.txt")
  : > "$RUN/lc_calls.txt"; : > "$RUN/lc_stdout_all.txt"; : > "$RUN/lc_stderr_all.txt"
  mem_start lc
  K=0
  for M in $(cat "$RUN/lc_module_list.txt"); do
    K=$((K + 1)); NOW=$(date +%s)
    if [ $((NOW - START_S + 150)) -gt "$LIMIT" ]; then ev "== time limit: stop before k=$K $M"; echo "$K" > "$RUN/lc_resume_from.txt"; RC=124; break; fi
    LEFT=$((LIMIT - (NOW - START_S)))
    stage "leanchecker k=$K $M"
    S=$(date +%s)
    if [ "$M" = Goldbach ]; then
      (cd "$LEAN" && timeout "$LEFT" lake env lean --run ../scripts/m8b_root_replay.lean "$M") > "$BIG/lc_out.txt" 2> "$BIG/lc_err.txt"; R=$?
    else
      (cd "$LEAN" && timeout "$LEFT" lake env "$LC" -v "$M") > "$BIG/lc_out.txt" 2> "$BIG/lc_err.txt"; R=$?
    fi
    E=$(( $(date +%s) - S ))
    tr -d '\r' < "$BIG/lc_out.txt" > "$BIG/lc_out_lf.txt"; tr -d '\r' < "$BIG/lc_err.txt" > "$BIG/lc_err_lf.txt"
    NERR=$(wc -c < "$BIG/lc_err_lf.txt")
    { echo "### k=$K $M exit=$R seconds=$E"; cat "$BIG/lc_out_lf.txt"; } >> "$RUN/lc_stdout_all.txt"
    { echo "### k=$K $M exit=$R stderr_bytes=$NERR"; cat "$BIG/lc_err_lf.txt"; } >> "$RUN/lc_stderr_all.txt"
    echo "$K $M $R $E $NERR" >> "$RUN/lc_calls.txt"
    DONE=$K
    if [ "$R" -ne 0 ] || [ "$NERR" -ne 0 ]; then ev "== leanchecker k=$K $M exit=$R stderr=$NERR; stop"; RC=1; break; fi
  done
  mem_stop
  "$PY" -B "$UTIL" olean "$RUN/olean_lc_end.txt" >> "$LOG" 2>&1
  verify src lc_end; verify scripts lc_end
fi

# ------------------------------------------------------------------------------------------------ check
if [ "$PHASE" = check ]; then
  start_checks check_start
  envinfo
  "$PY" -B "$UTIL" olean "$RUN/olean_check_start.txt" >> "$LOG" 2>&1
  mkdir -p "$RUN/cert"
  step frozenbox "$ROOT" "$PY" -B "$ROOT/code/scripts/faz5_iplus2_util.py" frozenbox "$BIG/frozen_BoxLemmaU.lean" &&
  step cert "$ROOT" "$PY" -B code/numerics/cert_box_iplus.py --out "$RUN/cert" --base "$BIG/frozen_BoxLemmaU.lean" --seed "$SEED" --compose-doc iplus2 &&
  step mkcheck "$ROOT" "$PY" -B "$UTIL" mkcheck real "$BIG/check.lean" "$BIG/check.json" &&
  step check "$LEAN" lake env lean "$BIG/check.lean" &&
  step mkneg "$ROOT" "$PY" -B "$UTIL" mkneg "$BIG/neg" &&
  for V in P N1 N2a N2b CA311 CA310; do step "neg_$V" "$LEAN" lake env lean "$BIG/neg/$V.lean" || break; done
  "$PY" -B "$UTIL" olean "$RUN/olean_check_end.txt" >> "$LOG" 2>&1
  cp "$BIG/check.json" "$RUN/check_meta.json"; cp "$BIG/neg/mkneg.json" "$RUN/mkneg.json" 2>/dev/null
  verify src check_end; verify scripts check_end
fi

# ------------------------------------------------------------------------------------------------ final
if [ "$PHASE" = final ]; then
  start_checks final_pre_metrics
  for P2 in build lc check; do
    stage "metrics $P2"
    "$PY" -B "$UTIL" metrics "$P2" --run "$RUN" --big "$BIG" --seed "$SEED" >> "$LOG" 2>&1; ev "== metrics $P2 exit=$?"
    DONE=$((DONE + 1))
  done
  # C1 (critic 1700): provisional call (metrics_final_pre.json, never FAILED.txt), post-metrics verification, final call
  "$PY" -B "$UTIL" final --run "$RUN" --pre >> "$LOG" 2>&1; ev "== final --pre exit=$?"
  verify src final_post_metrics; verify scripts final_post_metrics
  "$PY" -B "$UTIL" final --run "$RUN" >> "$LOG" 2>&1; MRC=$?
  ev "== final exit=$MRC (0 = all criteria true)"
  [ $MRC -ne 0 ] && RC=$MRC
fi

# ------------------------------------------------------------------------------------------------ end
mkdir -p "$RUN/out"
for f in $(cd "$OUT" && find . -type f -name '*.out' -o -type f -name '*.err' | sort); do
  SZ=$(stat -c %s "$OUT/$f"); [ "$SZ" -lt 2000000 ] && cp "$OUT/$f" "$RUN/out/$f"
done
: > "$RUN/big_files.txt"
for f in $(cd "$BIG" && find . -type f | grep -v '/old_build/' | sort); do
  echo "$BIG/${f#./} $(stat -c %s "$BIG/$f") $(sha256sum "$BIG/$f" | cut -d' ' -f1)" >> "$RUN/big_files.txt"
done
[ -d "$BIG/old_build" ] && echo "$BIG/old_build (directory; moved Goldbach build artefacts, see moved_build.txt) $(du -sb "$BIG/old_build" | cut -f1) -" >> "$RUN/big_files.txt"
ev "== phase end rc=$RC"
if [ $RC -eq 0 ]; then echo "$PHASE" >> "$RUN/phases_done.txt"; DONE=$NSTEPS; STAGE="faz $PHASE bitti"; progress "faz bitti; sonraki faz bekleniyor";
else STAGE="faz $PHASE"; progress "basarisiz rc=$RC (ayrinti log.txt)"; echo "FAILED: phase $PHASE rc=$RC ($(date '+%F %T'))" >> "$RUN/FAILED.txt"; fi
tail -5 "$LOG"
exit $RC
