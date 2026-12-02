"""
Compare the isolated (i+) C_new upper bound (independent3/S1_isolated.py) with the main computation.
Reads ONLY the key scenarios.full.iplus.C_rational_upper of the main run's metrics.json (definitions.md Version 1.5, 4(b)).

Run: <venv>/python.exe -B code/numerics/independent3/compare.py --mine <run dir> --main <metrics.json> --seed 0
"""
import argparse
import hashlib
import json
import os
import platform
import sys
from datetime import datetime
from fractions import Fraction

ap = argparse.ArgumentParser()
ap.add_argument("--mine", required=True)
ap.add_argument("--main", required=True)
ap.add_argument("--seed", type=int, default=0)
args = ap.parse_args()

HERE = os.path.abspath(__file__)
ROOT = os.path.abspath(os.path.join(os.path.dirname(HERE), "..", "..", ".."))
STAMP = datetime.now().strftime("%Y%m%d-%H%M%S")
OUT = os.path.join(ROOT, "results", "S1_independent_compare", STAMP)
os.makedirs(OUT, exist_ok=True)
logf = open(os.path.join(OUT, "log.txt"), "w", encoding="utf-8")


def log(m):
    print(m, flush=True)
    logf.write(m + "\n")


def sha(p):
    with open(p, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


mine_path = os.path.join(args.mine, "metrics.json")
with open(mine_path, encoding="utf-8") as f:
    mine_s = json.load(f)["C_new_upper"]
with open(args.main, encoding="utf-8") as f:
    main_raw = json.load(f)["scenarios"]["full"]["iplus"]["C_rational_upper"]
main_s = main_raw if isinstance(main_raw, str) else repr(main_raw)
log(f"mine  C_new_upper = {mine_s}  ({mine_path})")
log(f"main  scenarios.full.iplus.C_rational_upper = {main_s}  ({args.main})")
m = Fraction(mine_s)
a = Fraction(main_s.split("=")[0].strip()) if "/" in main_s else Fraction(main_s)
rel = (m - a) / a
absd = m - a
log(f"main as decimal = {float(a):.15g}")
log(f"difference mine - main = {float(absd):.6e}; relative = {float(rel):.6e}")
ok = abs(rel) <= Fraction(1, 10**6)
log(f"criterion |rel| <= 1e-6 (definitions.md v1.5 4(b)): {ok}")
log(f"main upper >= mine upper (main is the more conservative bound): {a >= m}")
res = {"run": STAMP, "seed": args.seed, "mine_C_new_upper": mine_s, "mine_source": mine_path + " -> C_new_upper",
       "main_C_rational_upper": main_s, "main_source": args.main + " -> scenarios.full.iplus.C_rational_upper",
       "main_decimal": float(a), "abs_diff_mine_minus_main": float(absd), "rel_diff_mine_minus_main": float(rel),
       "criterion_rel_le_1e-6": ok, "main_ge_mine": a >= m}
with open(os.path.join(OUT, "metrics.json"), "w", encoding="utf-8") as f:
    json.dump(res, f, indent=1)
with open(os.path.join(OUT, "command.txt"), "w", encoding="utf-8") as f:
    f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
with open(os.path.join(OUT, "seeds.txt"), "w", encoding="utf-8") as f:
    f.write(f"seed={args.seed} (deterministic; no random numbers)\n")
with open(os.path.join(OUT, "env.txt"), "w", encoding="utf-8") as f:
    f.write(f"python {sys.version}\nplatform {platform.platform()}\nsha256 {HERE} {sha(HERE)}\n"
            f"sha256 {mine_path} {sha(mine_path)}\nsha256 {args.main} {sha(args.main)}\n")
log(f"wrote {OUT}")
logf.close()
