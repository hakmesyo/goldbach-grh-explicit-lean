"""Sensitivity of the constant C to the parameters (ball interval arithmetic, full-precision evaluation).

The program supports three items of the article:
  * the sensitivity table of the constant (one parameter changed at a time, the others as in the theorem);
  * the constants for the larger thresholds X_0 = 10^20 and X_0 = 10^25;
  * the constant without the last term of the formula, i.e. the constant for all X >= 4 (upper end 2.900668567121).

Grid:
  lambda, kappa, b : x {0.95, 0.98, 1.02, 1.05}
  N_*              : x {0.5, 2, 10}
  X_0              : {4e18, 1e20, 1e25, 1e30, 1e40}  (N_* unchanged; only the last term of the formula changes)
  corollary        : formula without its last term, X_0 = 4e18
At every point the conditions (C1)-(C7) of the program are checked rigorously ((C6) is the monotonicity condition for the
46 monomials and 30 affine forms). A point that violates a condition is marked "invalid" and no value of C is written.
Regression: at the parameters of the theorem the upper end of C must be 1553202849607/500000000000.

Run from the repository root (about 30 s; <stamp> is the folder of the record in logs/sensitivity):
  python -B numerics/sensitivity.py --out out/sensitivity --seed 0 --compare logs/sensitivity/<stamp>/metrics.json
Quick test (coarse settings, 3 points, values not meant for use):
  python -B numerics/sensitivity.py --smoke --out out/sensitivity_smoke
The option --compare checks every point against a recorded metrics.json (exact equality of the rational upper ends and of
the recorded enclosures). Exit code 0 iff the regression and, if requested, the comparison hold.

The key preregistered_criterion_pm2pct_all_valid_C_le_3.5 of metrics.json is a criterion that was written down before
the first run of these computing functions: at every valid point at which lambda, kappa or b is changed by 2 %, the upper
end of C is at most 3.5. It is reported (true or false) and does not affect the exit code.

The record is in logs/sensitivity; logs/sensitivity/NOTE.md compares it with earlier runs of the same computing functions.
"""
import argparse
import csv
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sensitivity_common as IC  # noqa: E402
import C_lean_sensitivity as CL  # noqa: E402
import constants_4d_pre as c  # noqa: E402
from flint import arb  # noqa: E402

A = IC.A
INVALID = "invalid"

ap = argparse.ArgumentParser()
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0, help="recorded only; the program is deterministic")
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--progress", default=None, help="progress file (default: <out>/progress.txt)")
ap.add_argument("--compare", default=None, help="recorded metrics.json to compare with")
args = ap.parse_args()
if args.compare and not os.path.isfile(args.compare):
    ap.error("record not found: " + args.compare)


def grid():
    b, lam, kap, Ns = IC.PAR
    pts = [("base", "base", (b, lam, kap, Ns), IC.X0_TAB, False)]
    for f in (Fr(95, 100), Fr(98, 100), Fr(102, 100), Fr(105, 100)):
        pts.append((f"lambda x{float(f):g}", "lambda", (b, lam * f, kap, Ns), IC.X0_TAB, False))
    for f in (Fr(95, 100), Fr(98, 100), Fr(102, 100), Fr(105, 100)):
        pts.append((f"kappa x{float(f):g}", "kappa", (b, lam, kap * f, Ns), IC.X0_TAB, False))
    for f in (Fr(95, 100), Fr(98, 100), Fr(102, 100), Fr(105, 100)):
        pts.append((f"b x{float(f):g}", "b", (b * f, lam, kap, Ns), IC.X0_TAB, False))
    for f in (Fr(1, 2), Fr(2), Fr(10)):
        pts.append((f"N_* x{float(f):g}", "N_star", (b, lam, kap, Ns * f), IC.X0_TAB, False))
    for x in (Fr(10 ** 20), Fr(10 ** 25), Fr(10 ** 30), Fr(10 ** 40)):
        pts.append((f"X_0 = 1e{len(str(x.numerator)) - 1}", "X0", (b, lam, kap, Ns), x, False))
    pts.append(("corollary (no N_*/2 term)", "corollary", (b, lam, kap, Ns), IC.X0_TAB, True))
    return pts


def compare(points, path, log):
    """every point against the recorded one with the same parameters; labels and running times are not compared"""
    rec = json.load(open(path, encoding="utf-8"))["points"]
    key = ("b", "lambda", "kappa", "N_star", "X0", "corollary_no_Nstar_term")
    old = {tuple(P[k] for k in key): P for P in rec}
    skip = {"label", "group", "seconds"}
    n_ok, bad = 0, []
    for P in points:
        Q = old.get(tuple(P[k] for k in key))
        diff = ["point not recorded"] if Q is None else [k for k in P if k not in skip and P[k] != Q.get(k)]
        if diff:
            bad.append({"label": P["label"], "differs_in": diff})
        else:
            n_ok += 1
    res = {"recorded_file": path.replace(os.sep, "/"), "recorded_points": len(rec), "points": len(points), "identical": n_ok, "different": bad,
           "all_identical": n_ok == len(points) == len(rec)}
    log(f"comparison with the record: {n_ok} of {len(points)} points identical, record has {len(rec)} points -> "
        f"all identical: {res['all_identical']}" + (f"; different: {bad}" if bad else ""))
    return res


def main():
    R = IC.Run("sensitivity", args.out, args.progress, args.seed, args.smoke, [os.path.abspath(__file__)])
    log = R.log
    cfg = IC.COARSE if args.smoke else IC.FULL
    pts = grid()
    if args.smoke:
        pts = [pts[0], pts[1], pts[-1]]
    total = len(pts) + 1
    R.progress("auxiliary constants", 0, total)
    log(f"sensitivity started; smoke={args.smoke}; settings {cfg}; number of points {len(pts)}")
    CL.PROG = None
    K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
    n0r = CL.n0_tol(cfg["tol0"], log)
    C5 = bool(n0r["r"]["n0D1"].upper() <= arb(n0r["r"]["n0D1_rat"]) and n0r["r"]["n0z"].upper() <= arb(n0r["r"]["n0z_rat"]))
    M = {"label": "sensitivity of the constant C to the parameters; the constant of the theorem is 3.11",
         "settings": cfg, "t1": str(IC.T1), "n0_D1": str(n0r["r"]["n0D1_rat"]), "n0_zeta": str(n0r["r"]["n0z_rat"]),
         "C2m_rational": info["C2m_rational"], "C5_n0_valid": C5,
         "rule": "valid <=> (C1)-(C7) all true ((C6) rigorous, with L_0 = L_* at that point); no C is written at an invalid point",
         "points": []}
    rows = []
    for i, (label, group, par, X0, cor) in enumerate(pts):
        R.progress(f"point {label}", i + 1, total)
        t = time.time()
        ev = IC.C_at_x0(par, X0, K, n0r["n0"], cfg["tolU"])
        cond = dict(ev["cond"])
        cond["C5"] = C5
        valid = all(cond.values())
        failing = [k for k, v in cond.items() if not v]
        Cx = ev["C_cor"] if cor else ev["C"]
        U = ev["U"]
        P = {"label": label, "group": group, "b": str(par[0]), "lambda": str(par[1]), "kappa": str(par[2]),
             "N_star": str(par[3]), "X0": str(X0), "corollary_no_Nstar_term": cor,
             "conditions_C1_C7": cond, "valid": valid, "failing_conditions": failing,
             "estar": ev["estar"],
             "C_interval": (IC.dec(Cx) if valid else INVALID),
             "C_rational_upper": (str(c.dec_up(Cx, 12)) if valid else INVALID),
             "C_upper_12dp": (IC.updec(Cx, 12) if valid else INVALID),
             "C_upper": (IC.upd(Cx, 6) if valid else None),
             "C_lead_interval": IC.dec(ev["C_lead"]), "C_lead_upper": IC.upd(ev["C_lead"], 6),
             "X0_term": IC.dec(ev["X0_term"]), "prefactor": IC.dec(ev["pref"]), "K_plus_star": IC.dec(ev["K"]),
             "a1": IC.dec(ev["a1"]), "a0": IC.dec(ev["a0"]), "s_sharp": IC.dec(ev["s"]), "i_sharp": IC.dec(ev["i"]),
             "j_sharp": IC.dec(ev["j"]), "b_sharp": IC.dec(ev["b"]), "i0": IC.dec(ev["i0"]),
             "i0_lt_0": bool(ev["i0"] < 0), "eta_star": IC.dec(ev["eta"], 15), "m_b": IC.dec(ev["m_b"]),
             "m_b_branch": ev["m_b_branch"], "kappa_minus": IC.dec(ev["kapm"]), "cbar": IC.dec(U["cbar"]),
             "seg_unscaled": IC.dec(U["seg"]), "curve_unscaled": IC.dec(U["curve"]),
             "seconds": round(time.time() - t, 1)}
        M["points"].append(P)
        rows.append(P)
        log(f"[{label}] valid={valid} conditions={cond} C in {Cx} -> {P['C_rational_upper']}; C_lead in {ev['C_lead']}; "
            f"a1 {ev['a1']} a0 {ev['a0']} i0 {ev['i0']} ({P['seconds']}s)")
        R.dump(M)
    base = rows[0]
    reg = base["C_rational_upper"] == IC.REG_FULL
    M["regression_base_C_upper_equals_S1_rigorous"] = reg if not args.smoke else "smoke (coarse settings; no regression)"

    def collect(groups, factors):
        vals = []
        for P in rows:
            if P["group"] in groups and any(P["label"].endswith(f"x{f}") for f in factors):
                vals.append(P)
        return vals

    summ = {}
    for name, facs in (("pm2pct", ("0.98", "1.02")), ("pm5pct", ("0.95", "0.98", "1.02", "1.05"))):
        sel = collect(("lambda", "kappa", "b"), facs)
        val = [P for P in sel if P["valid"]]
        if val:
            lo = min(val, key=lambda P: Fr(P["C_rational_upper"]))
            hi = max(val, key=lambda P: Fr(P["C_rational_upper"]))
            summ[name] = {"n_points": len(sel), "n_valid": len(val), "invalid": [P["label"] for P in sel if not P["valid"]],
                          "C_upper_min": lo["C_rational_upper"], "C_upper_min_at": lo["label"],
                          "C_upper_min_decimal": lo["C_upper_12dp"],
                          "C_upper_max": hi["C_rational_upper"], "C_upper_max_at": hi["label"],
                          "C_upper_max_decimal": hi["C_upper_12dp"],
                          "all_valid_le_3.5": all(Fr(P["C_rational_upper"]) <= Fr(35, 10) for P in val)}
        else:
            summ[name] = {"n_points": len(sel), "n_valid": 0}
    M["summary"] = summ
    if "pm2pct" in summ and summ["pm2pct"].get("n_valid"):
        M["preregistered_criterion_pm2pct_all_valid_C_le_3.5"] = summ["pm2pct"]["all_valid_le_3.5"]
        M["preregistered_criterion_note"] = ("criterion written down before the first run of these computing functions: at every "
                                             "valid point with lambda, kappa or b changed by 2 %, the upper end of C is at most "
                                             "3.5; reported only, not part of the exit code")
    cor = [P for P in rows if P["group"] == "corollary"]
    if cor:
        M["corollary_constant"] = {"C_interval": cor[0]["C_interval"], "C_rational_upper": cor[0]["C_rational_upper"],
                                   "C_upper_12dp": cor[0]["C_upper_12dp"],
                                   "valid": cor[0]["valid"]}
    # CSV
    with open(os.path.join(R.out, "sensitivity_table.csv"), "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["label", "group", "b", "lambda", "kappa", "N_star", "X0", "valid", "failing_conditions",
                    "C_upper_rational", "C_upper_12dp", "C_lead_upper_6dp", "a1_upper", "a0_upper", "K_plus_star_upper",
                    "i0_upper"])
        for P in rows:
            w.writerow([P["label"], P["group"], P["b"], P["lambda"], P["kappa"], P["N_star"], P["X0"], P["valid"],
                        ";".join(P["failing_conditions"]), P["C_rational_upper"],
                        P["C_upper_12dp"], f"{P['C_lead_upper']:.6f}",
                        P["a1"][1], P["a0"][1], P["K_plus_star"][1], P["i0"][1]])
    ok = reg if not args.smoke else True
    if args.compare:
        M["comparison_with_record"] = compare(json.loads(json.dumps(rows, default=str)), args.compare, log)
        ok = ok and M["comparison_with_record"]["all_identical"]
    M["seconds"] = round(time.time() - R.t0, 1)
    M["status"] = "finished" if ok else "failed: regression or comparison does not hold"
    R.dump(M)
    R.progress("finished", total, total, status=M["status"])
    log(f"finished; status {M['status']}; summary {summ}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
