#!/usr/bin/env bash
# Phase 5 M8c: sha256 of every file under .lake/build (same command as faz5_M8b_check.sh build_hash) and comparison
# of the 128 old Goldbach .olean with the M8b end list.
# Usage: bash code/scripts/m8c_buildhash.sh <outdir> <label> [new_module ...]
#   writes <outdir>/build_sha256_<label>.txt and <outdir>/olean_compare_<label>.json; exit = compare exit code.
set -u
OUT="$1"; LABEL="$2"; shift 2
ROOT="<project>"
PY="<data>/venv/Scripts/python.exe"
BUILD_DIR="<data>/cache/lean/.lake/build"
M8B_LIST="$ROOT/results/faz5_M8b/20261129-213746/build_sha256_end.txt"
mkdir -p "$OUT"
(cd "$BUILD_DIR" && find . -type f | sort | xargs -d '\n' sha256sum) > "$OUT/build_sha256_$LABEL.txt"
"$PY" -B "$ROOT/code/scripts/m8c_olean_compare.py" "$M8B_LIST" "$OUT/build_sha256_$LABEL.txt" \
  "$OUT/olean_compare_$LABEL.json" "$@"
