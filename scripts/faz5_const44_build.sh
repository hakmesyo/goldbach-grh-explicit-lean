#!/usr/bin/env bash
# Phase 5 "M2½" — constant renewal C = 22/5 (definitions.md Sürüm 1.3):
#  1. regenerate the certificates with the Sürüm 1.3 parameters (kappa = 3773/10000, a0 = a0-natural of Lemma U-natural):
#     cert_box_2b.py (BoxLemmaU, BoxEstar), gen_all.py (Primes10k, EulerProducts, SharpDefs, SharpBounds, LemmaUa1,
#     Compose), gen_estar_2c.py (EstarForms, EstarMono), faz5_const44_axioms_gen.py (Const44Axioms);
#  2. regression: the same generators with --params 1.1 into the big-file path; compare byte-for-byte with the
#     archived Sürüm 1.1 sources (archive_pre_20261127-163517) -> regression.json (hashes only in results/);
#  3. remove the build outputs of the changed modules and of everything that imports them, build them one at a time
#     in dependency order (sequential: parallel Lean processes exhaust RAM), then the root target;
#  4. #print axioms ONCE from the build of Goldbach.Cert.Const44Axioms (multi-line outputs joined), forbidden-token
#     scan of all library sources, metrics.json (faz5_const44_metrics.py).
# Usage: bash code/scripts/faz5_const44_build.sh --run <results/faz5_const44/STAMP> [--seed N]
#   The run directory must already contain prereg.md. Deterministic; --seed is recorded only.
set -u
SEED=0
RUN=""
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
BIGROOT="<data>/results_big/faz5_const44"
ARCH="$BIGROOT/archive_pre_20261127-163517"
[ -z "$RUN" ] && { echo "--run required"; exit 2; }
case "$RUN" in /*|?:*) ;; *) RUN="$ROOT/$RUN";; esac
[ -f "$RUN/prereg.md" ] || { echo "prereg.md missing in $RUN"; exit 2; }
STAMP=$(basename "$RUN")
BIG="$BIGROOT/$STAMP"
PROG="$ROOT/results/_progress/faz5_const44.txt"
LIMIT=${RUN_LIMIT_S:-7000}
export PATH="$HOME/.elan/bin:$PATH"
CERTMODS="BoxLemmaU BoxEstar SharpDefs SharpBounds LemmaUa1 Compose Close2cBasic EstarDefs EstarForms EstarMono Close2c Close2d Step2aAxioms Step2cAxioms Step2dAxioms BoxAxioms"
MODS="Goldbach.Cert.BoxLemmaU Goldbach.Cert.BoxEstar Goldbach.Cert.SharpDefs Goldbach.Cert.SharpBounds Goldbach.Cert.LemmaUa1"
MODS="$MODS Goldbach.TheoremA Goldbach.AxiomsFaz5 Goldbach.Cert.Compose Goldbach.Cert.Close2cBasic Goldbach.Cert.EstarDefs"
MODS="$MODS Goldbach.Cert.EstarForms Goldbach.Cert.EstarMono Goldbach.Cert.Close2c Goldbach.Cert.Close2d"
MODS="$MODS Goldbach.Cert.BoxAxioms Goldbach.Cert.Step2aAxioms Goldbach.Cert.Step2cAxioms Goldbach.Cert.Step2dAxioms"
MODS="$MODS Goldbach.Elementary.Chebyshev Goldbach.Elementary.Step3Axioms Goldbach.Analytic.LemmaEK Goldbach.Cert.Const44Axioms"
NM=$(echo $MODS | wc -w)
GEN="BoxLemmaU.lean BoxEstar.lean Primes10k.lean EulerProducts.lean SharpDefs.lean SharpBounds.lean LemmaUa1.lean Compose.lean EstarForms.lean EstarMono.lean Const44Axioms.lean"
START=$(date '+%Y-%m-%d %H:%M:%S'); START_S=$(date +%s)
mkdir -p "$BIG"

progress() { # stage status done
  {
    echo "deney: faz5_const44"
    echo "kosu klasoru: $RUN"
    echo "asama: $1"
    echo "biten/toplam: ${3:--}"
    echo "baslangic (kayit kosusu): $START"
    echo "son guncelleme: $(date '+%Y-%m-%d %H:%M:%S')"
    echo "TAHMIN bitis: gelistirme derlemelerine gore ~15-30 dk (TAHMIN)"
    echo "durum: $2"
  } > "$PROG"
}

{
  echo "cwd: $ROOT"
  echo "command: bash code/scripts/faz5_const44_build.sh --run $RUN --seed $SEED   ($(date '+%F %T'))"
  echo "step 1a: $PY -B code/numerics/cert_box_2b.py --params 1.3 --lean-dir code/lean/Goldbach/Cert --out <run>/cert_box --progress results/_progress/faz5_const44_py.txt --seed $SEED"
  echo "step 1b: $PY -B code/numerics/lean_certs/gen_all.py --params 1.3 --out <run>/gen_all --seed $SEED"
  echo "step 1c: $PY -B code/numerics/lean_certs/gen_estar_2c.py --params 1.3 --lean-dir code/lean/Goldbach/Cert --ref <run>/cert_box/cert_python.json --bounds <run>/gen_all/bounds.json --out <run>/gen_estar --seed $SEED"
  echo "step 1d: $PY -B code/scripts/faz5_const44_axioms_gen.py"
  echo "step 1e (regression, Sürüm 1.1): same generators with --params 1.1 --lean-dir $BIG/regress_v11 (outputs in the big-file path), byte comparison with $ARCH/code_lean_Goldbach.tar"
  echo "step 2: (cd code/lean && for M in $MODS; do lake build \$M; done; lake build)   [sequential, one module per lake call; build outputs of the changed modules and their dependents removed first]"
} > "$RUN/command.txt"
echo "seed=$SEED (recorded only; deterministic, no randomness)" > "$RUN/seeds.txt"

(cd "$LEAN/Goldbach/Cert" && sha256sum $GEN 2>/dev/null) > "$RUN/generated_sha256_before.txt"
progress "python ureticiler" calisiyor "0/3"
echo "== python start $(date '+%F %T')" > "$RUN/log.txt"
mkdir -p "$RUN/cert_box" "$RUN/gen_all" "$RUN/gen_estar" "$RUN/regress_v11"
PYRC=0
run_py() { echo "-- $*" >> "$RUN/python_stdout.txt"; ( cd "$ROOT" && "$PY" -B "$@" ) >> "$RUN/python_stdout.txt" 2>&1; local r=$?; [ $r -ne 0 ] && PYRC=$r; return $r; }
: > "$RUN/python_stdout.txt"
run_py code/numerics/cert_box_2b.py --params 1.3 --lean-dir code/lean/Goldbach/Cert --out "$RUN/cert_box" \
  --progress results/_progress/faz5_const44_py.txt --seed "$SEED" \
&& run_py code/numerics/lean_certs/gen_all.py --params 1.3 --out "$RUN/gen_all" --seed "$SEED" \
&& run_py code/numerics/lean_certs/gen_estar_2c.py --params 1.3 --lean-dir code/lean/Goldbach/Cert \
     --ref "$RUN/cert_box/cert_python.json" --bounds "$RUN/gen_all/bounds.json" --out "$RUN/gen_estar" --seed "$SEED" \
&& run_py code/scripts/faz5_const44_axioms_gen.py
# regression (Sürüm 1.1), outputs to the big-file path
if [ $PYRC -eq 0 ]; then
  R11="$BIG/regress_v11"; mkdir -p "$R11/lean" "$R11/box" "$R11/gen" "$R11/orig"
  run_py code/numerics/cert_box_2b.py --params 1.1 --lean-dir "$R11/lean" --out "$R11/box" --seed "$SEED" \
  && run_py code/numerics/lean_certs/gen_all.py --params 1.1 --lean-dir "$R11/lean" --out "$R11/gen" --seed "$SEED" \
  && run_py code/numerics/lean_certs/gen_estar_2c.py --params 1.1 --lean-dir "$R11/lean" --ref "$R11/box/cert_python.json" \
       --bounds "$R11/gen/bounds.json" --out "$R11/box" --seed "$SEED"
  tar --force-local -xf "$ARCH/code_lean_Goldbach.tar" -C "$R11/orig"
  "$PY" -B -c "
import hashlib,json,os,sys
r11,orig,out=sys.argv[1],sys.argv[2],sys.argv[3]
res={}
for f in sorted(os.listdir(r11)):
    a=open(os.path.join(r11,f),'rb').read(); p=os.path.join(orig,'code','lean','Goldbach','Cert',f)
    b=open(p,'rb').read() if os.path.exists(p) else None
    res[f]={'sha256_regenerated':hashlib.sha256(a).hexdigest(),'sha256_archived':hashlib.sha256(b).hexdigest() if b else None,'byte_identical':a==b}
j={'files':res,'all_byte_identical':all(v['byte_identical'] for v in res.values()) and len(res)==10,
   'archive':sys.argv[4]}
a=json.load(open(os.path.join(sys.argv[5],'cert_python.json'),encoding='utf-8')); b=json.load(open(sys.argv[6],encoding='utf-8'))
j['cert_python_v11_equal_to_step2b_except_new_keys']=all(a.get(k)==b[k] for k in b if k!='seconds')
json.dump(j,open(out,'w',encoding='utf-8'),indent=1)
print('regression all_byte_identical',j['all_byte_identical'],'cert_python_equal',j['cert_python_v11_equal_to_step2b_except_new_keys'])
" "$R11/lean" "$R11/orig" "$RUN/regress_v11/regression.json" "$ARCH" "$R11/box" "$ROOT/results/faz5_step2b/20261127-001110/cert_python.json" >> "$RUN/python_stdout.txt" 2>&1 || PYRC=$?
  (cd "$BIG" && find regress_v11/lean regress_v11/box regress_v11/gen -type f | sort | xargs sha256sum) > "$RUN/regress_v11/big_files_sha256.txt"
  rm -rf "$R11/orig"
  { echo "# big files of this run (path, size bytes, sha256)"; (cd "$BIG" && find . -type f | sort | while read f; do echo "$BIG/${f#./}  $(stat -c %s "$f")  $(sha256sum "$f" | cut -d' ' -f1)"; done); } > "$RUN/big_files.txt"
fi
echo "== python exit=$PYRC $(date '+%F %T')" >> "$RUN/log.txt"
cat "$RUN/python_stdout.txt" >> "$RUN/log.txt"
(cd "$LEAN/Goldbach/Cert" && sha256sum $GEN) > "$RUN/generated_sha256_after.txt"
if [ $PYRC -ne 0 ]; then progress "python" "basarisiz exit=$PYRC" "0/3"; exit $PYRC; fi

{
  (cd "$LEAN" && lean --version); (cd "$LEAN" && lake --version)
  echo "--- lean-toolchain: $(cat "$LEAN/lean-toolchain")"
  echo "--- manifest (name rev)"
  "$PY" -B -c "import json,sys;m=json.load(open(sys.argv[1]));[print(p['name'],p['rev']) for p in m['packages']]" "$LEAN/lake-manifest.json"
  echo "--- python / packages"
  "$PY" -B -c "import sys,flint,mpmath;print(sys.version);print('python-flint',flint.__version__);print('mpmath',mpmath.__version__)"
  echo "--- sha256 (all Lean sources of the library, after generation)"
  (cd "$LEAN" && sha256sum Goldbach.lean && find Goldbach -name '*.lean' | sort | xargs sha256sum)
  echo "--- sha256 (generators and scripts)"
  (cd "$ROOT" && sha256sum code/numerics/cert_box_2b.py code/numerics/C_4d.py code/numerics/C_4d_A6sharp.py \
     code/numerics/C_lean_sensitivity.py code/numerics/constants_4d_pre.py code/numerics/lean_certs/*.py \
     code/scripts/faz5_const44_build.sh code/scripts/faz5_const44_metrics.py code/scripts/faz5_const44_axioms_gen.py \
     code/scripts/extract_print_axioms.py)
  echo "OS: $(uname -a)"
  echo "CPU: $(powershell -NoProfile -Command "(Get-CimInstance Win32_Processor).Name" 2>/dev/null | tr -d '\r')"
  echo "RAM GB: $(powershell -NoProfile -Command "[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)" 2>/dev/null | tr -d '\r')"
} > "$RUN/env.txt" 2>&1

(cd "$LEAN" && grep -n -E "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b" Goldbach.lean $(find Goldbach -name '*.lean' | sort)) > "$RUN/forbidden_scan.txt" 2>&1

# remove build outputs of the changed modules and of their dependents (Mathlib and unchanged modules reused)
for m in $CERTMODS Const44Axioms; do
  rm -f "$LEAN/.lake/build/lib/lean/Goldbach/Cert/$m".* "$LEAN/.lake/build/ir/Goldbach/Cert/$m".*
done
for m in TheoremA AxiomsFaz5; do rm -f "$LEAN/.lake/build/lib/lean/Goldbach/$m".* "$LEAN/.lake/build/ir/Goldbach/$m".*; done
for m in Chebyshev Step3Axioms; do rm -f "$LEAN/.lake/build/lib/lean/Goldbach/Elementary/$m".* "$LEAN/.lake/build/ir/Goldbach/Elementary/$m".*; done
rm -f "$LEAN/.lake/build/lib/lean/Goldbach/Analytic/LemmaEK".* "$LEAN/.lake/build/ir/Goldbach/Analytic/LemmaEK".*
rm -f "$LEAN/.lake/build/lib/lean/Goldbach.olean" "$LEAN/.lake/build/lib/lean/Goldbach.ilean" \
      "$LEAN/.lake/build/lib/lean/Goldbach.trace" "$LEAN/.lake/build/ir/Goldbach".*

echo "== lake build start $(date '+%F %T')" >> "$RUN/log.txt"
B0=$(date +%s)
(
  cd "$LEAN"
  for M in $MODS; do
    S=$(date +%s)
    echo "== lake build $M start $(date '+%F %T')"
    NOW=$(date +%s); LEFT=$((LIMIT - (NOW - B0)))
    [ $LEFT -le 0 ] && { echo "== time limit reached before $M"; exit 124; }
    timeout $LEFT lake build $M || { R=$?; echo "== lake build $M exit=$R"; exit $R; }
    echo "== lake build $M done seconds=$(( $(date +%s) - S ))"
  done
  S=$(date +%s)
  echo "== lake build (root target Goldbach) start $(date '+%F %T')"
  NOW=$(date +%s); LEFT=$((LIMIT - (NOW - B0)))
  timeout $LEFT lake build || { R=$?; echo "== lake build (root) exit=$R"; exit $R; }
  echo "== lake build (root target Goldbach) done seconds=$(( $(date +%s) - S ))"
) > "$RUN/build_log.txt" 2>&1 &
PID=$!
while kill -0 $PID 2>/dev/null; do
  N=$(grep -c "^== lake build .* done seconds" "$RUN/build_log.txt" 2>/dev/null)
  progress "lake build" calisiyor "2/3 (modul: $N/$((NM+1)))"
  sleep 20
done
wait $PID; RC=$?
END_S=$(date +%s)
echo "== lake build exit=$RC seconds=$((END_S-B0)) $(date '+%F %T')" >> "$RUN/log.txt"
cat "$RUN/build_log.txt" >> "$RUN/log.txt"
"$PY" -B "$ROOT/code/scripts/extract_print_axioms.py" "$RUN/build_log.txt" \
  "== lake build Goldbach.Cert.Const44Axioms start" "== lake build Goldbach.Cert.Const44Axioms done" "$RUN/print_axioms.txt"
{ echo "Lean source bytes / lines (new and regenerated modules):"; (cd "$LEAN/Goldbach" && wc -c -l Analytic/LemmaEK.lean Cert/BoxLemmaU.lean Cert/BoxEstar.lean Cert/SharpDefs.lean Cert/SharpBounds.lean Cert/LemmaUa1.lean Cert/Compose.lean Cert/EstarForms.lean Cert/EstarMono.lean Cert/Const44Axioms.lean TheoremA.lean Elementary/Chebyshev.lean Cert/Close2cBasic.lean); } > "$RUN/code_size.txt"
progress "metrics" calisiyor "3/3"
"$PY" -B "$ROOT/code/scripts/faz5_const44_metrics.py" "$RUN" "$RC" "$((END_S-B0))" "$SEED" "$((END_S-START_S))"
MRC=$?
if [ $RC -eq 0 ] && [ $MRC -eq 0 ]; then progress "bitti" "bitti" "3/3"; else progress "lake build/metrics" "basarisiz build=$RC metrics=$MRC (124 = zaman siniri)" "-"; fi
echo "$RUN"
exit $RC
