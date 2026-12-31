"""Relative differences between the records of the two programs for the constant for all X >= 4.

The program reads two records of this repository:

  first  : logs/corollary_X0/20261231-175101/metrics.json             (numerics/corollary_X0.py)
  second : logs/corollary_X0_independent/20261231-175439/metrics.json (numerics/independent4/corollary_X0_independent.py)

For each quantity that both records give for the variants V1 and V2 (the two constants C_cor^V1 and C_cor^V2 and the
intermediate quantities at N = X_0), it takes the upper end in each record and computes

  rel = (upper end in the first record - upper end in the second record) / |upper end in the second record|

in exact rational arithmetic (the upper ends are read as decimal strings). The largest |rel| is reported rounded upward to
two and to three significant digits. No computation of the constants is repeated; only the standard library is used.

Checks (exit code 0 if and only if all hold): every |rel| is at most 1e-6, and both records state that all conditions of
both variants hold.

Run from the repository root (about one second):
  python -B numerics/independent4/compare_corollary.py --out out/compare_corollary --seed 0
Output: metrics.json, log.txt, command.txt, seeds.txt, env.txt in the folder given with --out.
"""
import argparse
import hashlib
import json
import math
import os
import platform
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
FIRST = "logs/corollary_X0/20261231-175101/metrics.json"
SECOND = "logs/corollary_X0_independent/20261231-175439/metrics.json"
TOL = F(1, 10 ** 6)
# (variant, key in the first record, key in the second record)
PAIRS = [
    ("V1", "C_cor_V1", "C_cor_V1"),
    ("V1", "Delta_sharp(X0)", "Delta#(X0)"),
    ("V1", "I_sharp(X0)", "I#(X0)"),
    ("V1", "J_sharp(X0)", "J#(X0)"),
    ("V1", "V_sharp(X0)", "V#(X0)"),
    ("V1", "F(X0)", "F(X0)"),
    ("V1", "eta(X0)", "eta(X0)"),
    ("V2", "C_cor_V2", "C_cor_V2"),
    ("V2", "i0", "i0"),
    ("V2", "eps_I_sharp(X0)/X0", "epsI#(X0)/X0"),
    ("V2", "i1", "i1"),
    ("V2", "sigma_sharp(X0)/X0^{3/4}", "sigma#(X0)/X0^(3/4)"),
    ("V2", "d", "d"),
    ("V2", "h(0)", "h(0)"),
    ("V2", "h(u0)", "h(u0)"),
    ("V2", "lambda/4+i1*u0", "lambda/4+i1*u0"),
    ("V2", "I_prime(X0)", "I'(X0)"),
]


def sha_file(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def upper_first(v):
    """first record: [lower, upper] as decimal strings"""
    return v[1], F(v[1])


def upper_second(v):
    """second record: {"enclosure", "lower", "upper"} with decimal strings"""
    return v["upper"], F(v["upper"])


def sig_up(q, n):
    """q > 0 rounded upward to n significant digits, as a string m.mm...e+k"""
    if q == 0:
        return "0"
    e = math.floor(math.log10(float(q)))
    while F(10) ** e > q:
        e -= 1
    while F(10) ** (e + 1) <= q:
        e += 1
    s = F(10) ** (n - 1 - e)
    k = math.ceil(q * s)
    if k >= 10 ** n:
        k //= 10
        e += 1
        k = math.ceil(q * F(10) ** (n - 1 - e))
    digits = str(k)
    return "%s.%se%+d" % (digits[0], digits[1:], e) if n > 1 else "%se%+d" % (digits, e)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    logf = open(os.path.join(a.out, "log.txt"), "w", encoding="utf-8", newline="\n")

    def log(m):
        print(m, flush=True)
        logf.write(m + "\n")

    with open(os.path.join(a.out, "command.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("cwd: %s\n%s -B %s\n" % (os.getcwd(), sys.executable, " ".join(sys.argv)))
    with open(os.path.join(a.out, "seeds.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("seed=%d (recorded only; the program is deterministic and uses no random numbers)\n" % a.seed)
    p1, p2 = os.path.join(REPO, *FIRST.split("/")), os.path.join(REPO, *SECOND.split("/"))
    with open(os.path.join(a.out, "env.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("python %s\nplatform %s\n" % (sys.version, platform.platform()))
        f.write("sha256 numerics/independent4/compare_corollary.py %s  [this program]\n" % sha_file(os.path.abspath(__file__)))
        f.write("sha256 %s %s  [first record]\n" % (FIRST, sha_file(p1)))
        f.write("sha256 %s %s  [second record]\n" % (SECOND, sha_file(p2)))
    m1 = json.load(open(p1, encoding="utf-8"))
    m2 = json.load(open(p2, encoding="utf-8"))
    rows = []
    for var, k1, k2 in PAIRS:
        s1, u1 = upper_first(m1[var][k1])
        s2, u2 = upper_second(m2[var][k2])
        rel = (u1 - u2) / abs(u2)
        rows.append({"variant": var, "quantity_first": k1, "quantity_second": k2, "upper_first": s1, "upper_second": s2,
                     "rel_diff": float(rel), "abs_rel_diff_2sig_up": sig_up(abs(rel), 2), "abs_rel_diff_3sig_up": sig_up(abs(rel), 3),
                     "_abs": abs(rel)})
        log("%-3s %-26s %-22s rel %+.4e" % (var, k1, k2, float(rel)))
    big = max(rows, key=lambda r: r["_abs"])
    within = all(r["_abs"] <= TOL for r in rows)
    cond = {"first_V1_conditions_hold": m1["V1"]["conditions_hold"], "first_V2_conditions_hold": m1["V2"]["conditions_hold"],
            "second_V1_all_conditions_hold": m2["V1"]["all_conditions_hold"],
            "second_V2_all_conditions_hold": m2["V2"]["all_conditions_hold"]}
    ok = within and all(v is True for v in cond.values())
    for r in rows:
        del r["_abs"]
    M = {"first_record": FIRST, "second_record": SECOND, "n_quantities": len(rows), "rows": rows,
         "largest_abs_rel_diff": float(abs(F(big["upper_first"]) - F(big["upper_second"])) / abs(F(big["upper_second"]))),
         "largest_abs_rel_diff_2sig_up": big["abs_rel_diff_2sig_up"], "largest_abs_rel_diff_3sig_up": big["abs_rel_diff_3sig_up"],
         "largest_at": "%s %s" % (big["variant"], big["quantity_first"]),
         "C_cor_V1_abs_rel_diff_2sig_up": rows[0]["abs_rel_diff_2sig_up"], "C_cor_V2_abs_rel_diff_2sig_up": rows[7]["abs_rel_diff_2sig_up"],
         "all_within_1e-6": within, "conditions": cond, "all_checks_hold": ok, "seed": a.seed}
    json.dump(M, open(os.path.join(a.out, "metrics.json"), "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    log("largest |rel| = %.6e at %s; rounded up: %s (2 significant digits), %s (3 significant digits)" % (
        M["largest_abs_rel_diff"], M["largest_at"], M["largest_abs_rel_diff_2sig_up"], M["largest_abs_rel_diff_3sig_up"]))
    log("all |rel| <= 1e-6: %s; conditions of both variants hold in both records: %s" % (within, all(v is True for v in cond.values())))
    log("ALL_CHECKS_HOLD" if ok else "SOME_CHECK_FAILED")
    logf.close()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
