"""The two branches of the segment entry of a_0: fixed subdivisions of [0, cbar] and their bounds.

On the segment t = 1, 0 <= u <= cbar, the bound a_0 takes the larger of two branches. They are the functions phi0x and
phi0d of make_lemma_iplus in sensitivity_common.py (the same computing statements as in S1_rigorous.py):
  first branch  (phi0x, with U_zeta):  (U_zeta(u) - (L_*/2)(c_A + c_B (1+u))) (1+u^2)^(-1/4);
  second branch (phi0d, with the D1 terms): (b_A + (1+u) b_B(u) + d_{n0D1}(u)) (1+u^2)^(-1/4).
The program uses the parameters of the theorem and the full-precision constants n_0 (tolerance 1e-6). It checks two
criteria on fixed subdivisions of [0, cbar]. The division points are listed below (FIRST_POINTS, SECOND_POINTS) as fractions
of cbar.
  * First branch, 7 subintervals: on each subinterval I with midpoint m and radius r, the upper bound
    min(sup F(I), F(m) + r sup|F'(I)|) is negative.
  * Second branch, 31 subintervals: on each subinterval the lower bound of F'(I) is positive.
F and F' are enclosed in ball arithmetic; F' by automatic differentiation (python-flint arb_series). So the first branch is
negative and the second is increasing on [0, cbar]. The segment entry of a_0 is then (kappa lambda)^(1/2) times the second
branch at u = cbar.

The endpoints of a subinterval [i/2^l, (i+1)/2^l] of [0, 1] are computed by l successive halvings of [0, cbar], as in a
bisection. The listed subdivisions are the result of such a bisection: a subinterval is halved until the criterion holds,
the left half first. The program also runs this bisection and checks that it ends with exactly the listed subintervals and
the same bounds.

Output (run folder):
  subintervals.csv  branch, k, ends as fractions of cbar, ends in u (6 decimals), bound (first branch: upper bound of F,
                    rounded up to 6 decimals; second branch: lower bound of F', rounded down to 6 decimals), which of the
                    two upper bounds is the smaller (first branch)
  metrics.json, log.txt, command.txt, seeds.txt, env.txt, progress.txt

Checks (exit code 0 iff all hold): the listed points rise from 0 to 1 and every subinterval has the form [i/2^l, (i+1)/2^l];
the criterion holds on all 7 and all 31 subintervals; the largest upper bound of the first branch is at most -1.723 and the
smallest lower bound of the derivative of the second branch is at least 0.0216; the bisection ends with the listed
subintervals and the same bounds; the value of the second branch at cbar lies in the enclosure of the maximum on the segment
that make_lemma_iplus computes by branch and bound; regression: the upper end of a_0 rounded up to 12 decimals is
3.264414421332.

Run from the repository root (about 10 s):
  python -B numerics/segment_branches.py --out out/segment_branches --seed 0
Quick test (coarse settings, values not meant for use; the subdivisions may differ, and the checks that refer to the listed
subdivisions and to the regression are reported but not required):
  python -B numerics/segment_branches.py --smoke --out out/segment_branches_smoke
"""
import argparse
import csv
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sensitivity_common as IC  # noqa: E402
import C_lean_sensitivity as CL  # noqa: E402
import constants_4d_pre as c  # noqa: E402
from flint import arb, arb_series  # noqa: E402

A, ZERO, ONE = IC.A, IC.ZERO, IC.ONE

ap = argparse.ArgumentParser(description="fixed subdivisions for the two branches of the segment entry of a_0")
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0, help="recorded only; the program is deterministic")
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--progress", default=None, help="progress file (default: <out>/progress.txt)")
args = ap.parse_args()

# division points, as fractions of cbar
FIRST_POINTS = ("0", "1/32", "1/16", "1/8", "1/4", "1/2", "3/4", "1")
SECOND_POINTS = ("0", "1/64", "3/128", "1/32", "5/128", "3/64", "7/128", "1/16", "9/128", "5/64", "11/128", "3/32",
                 "13/128", "7/64", "1/8", "9/64", "5/32", "11/64", "3/16", "7/32", "1/4", "9/32", "5/16", "11/32", "3/8",
                 "7/16", "1/2", "9/16", "5/8", "3/4", "7/8", "1")
FIRST_MAX_PRINTED = Fr(-1723, 1000)    # largest upper bound of the first branch is at most this value
SECOND_MIN_PRINTED = Fr(216, 10000)    # smallest lower bound of the derivative of the second branch is at least this value
REG_A0_12DP = "3.264414421332"         # upper end of a_0, rounded up to 12 decimals (record logs/forms_monomials)


def rat(x):
    r = c.exact_rat(x)
    return Fr(int(r.p), int(r.q))


def fixed(q, k, up):
    """q rounded to k decimals, upward (up=True) or downward, as a decimal string"""
    n = q.numerator * 10 ** k
    n = -((-n) // q.denominator) if up else n // q.denominator
    sg = "-" if n < 0 else ""
    n = abs(n)
    return f"{sg}{n // 10 ** k}.{n % 10 ** k:0{k}d}"


def enc(x, k=15):
    return [fixed(rat(A(x).lower()), k, False), fixed(rat(A(x).upper()), k, True)]


def dyadic_parts(points):
    """[(level l, index i)] for the subintervals [p_j, p_{j+1}] = [i/2^l, (i+1)/2^l]; None if a part is not of this form"""
    pts = [Fr(p) for p in points]
    if pts[0] != 0 or pts[-1] != 1 or any(b <= a for a, b in zip(pts, pts[1:])):
        return None
    out = []
    for a, b in zip(pts, pts[1:]):
        w = b - a
        if w.numerator != 1 or w.denominator & (w.denominator - 1):
            return None
        lev = w.denominator.bit_length() - 1
        i = a * w.denominator
        if i.denominator != 1:
            return None
        out.append((lev, int(i)))
    return out


def ends(cbar, lev, i):
    """endpoints of [i/2^lev, (i+1)/2^lev] * cbar by lev successive halvings of [0, cbar] (as in the bisection)"""
    x0, x1 = ZERO, cbar
    for k in range(lev - 1, -1, -1):
        m = (x0 + x1) / 2
        if (i >> k) & 1:
            x0 = m
        else:
            x1 = m
    return x0, x1


def bound(f, x0, x1, mode):
    """mode 'neg': upper bound min(sup F(I), F(m) + r sup|F'(I)|) and whether it is < 0;
       mode 'inc': lower bound of F'(I) and whether it is > 0"""
    X = arb.union(x0, x1)
    sr = f(arb_series([X, ONE], prec=2))
    if mode == "inc":
        v = sr[1].lower()
        return v, bool(v > 0), "inf F'(I)"
    m, r = (x0 + x1) / 2, (x1 - x0) / 2
    u1 = sr[0].upper()
    u2 = f(m).upper() + (abs(sr[1]) * r).upper()
    v, via = (u1, "sup F(I)") if u1 < u2 else (u2, "F(m)+r sup|F'(I)|")
    v = v.upper()  # the sum u2 is a ball; its upper end is the bound (v < 0 for the ball iff for its upper end)
    return v, bool(v < 0), via


def bisection(f, cbar, mode, max_boxes=100000):
    """halve [0, cbar] until the criterion holds on every part, left half first; returns [(level, index, bound, via)]"""
    st, out = [(ZERO, cbar, 0, 0)], []
    while st:
        x0, x1, lev, i = st.pop()
        v, ok, via = bound(f, x0, x1, mode)
        if ok:
            out.append((lev, i, v, via))
            continue
        if len(out) + len(st) > max_boxes or lev > 60:
            return None
        m = (x0 + x1) / 2
        st.append((m, x1, lev + 1, 2 * i + 1))
        st.append((x0, m, lev + 1, 2 * i))
    return out


def main():
    R = IC.Run("segment_branches", args.out, args.progress, args.seed, args.smoke, [os.path.abspath(__file__)])
    log = R.log
    cfg = IC.COARSE if args.smoke else IC.FULL
    total = 4
    R.progress("constants n_0", 0, total)
    log(f"fixed subdivisions for the two branches of the segment entry of a_0; smoke={args.smoke}; settings {cfg}")
    log("ROUNDING: upper bounds are rounded up, lower bounds down")
    n0r = CL.n0_tol(cfg["tol0"], log)
    lam, kap, Ns = A(IC.PAR[1]), A(IC.PAR[2]), A(IC.PAR[3])
    kapm = kap - 1 / Ns.sqrt()
    R.progress("bound a_0", 1, total)
    U = IC.make_lemma_iplus(Ns)(lam, kap, kapm, n0r["n0"]["D1"], n0r["n0"]["z"], tol=arb(cfg["tolU"]))
    cbar, skl = U["cbar"], U["skl"]
    a0_12 = fixed(rat(U["a0"].upper()), 12, True)
    log(f"cbar in {enc(cbar)}; a_0 in {enc(U['a0'])}, upper end rounded up {a0_12}")

    R.progress("fixed subdivisions", 2, total)
    rows, branches = [], {}
    for name, f, mode, points in (("first", U["phi0x"], "neg", FIRST_POINTS), ("second", U["phi0d"], "inc", SECOND_POINTS)):
        parts = dyadic_parts(points)
        res = []
        if parts is not None:
            for k, (lev, i) in enumerate(parts, 1):
                x0, x1 = ends(cbar, lev, i)
                v, ok, via = bound(f, x0, x1, mode)
                res.append((lev, i, v, via, ok))
                rows.append({"branch": name, "k": k, "from_cbar": str(Fr(i, 2 ** lev)), "to_cbar": str(Fr(i + 1, 2 ** lev)),
                             "u_from": fixed(rat(x0.mid()), 6, False), "u_to": fixed(rat(x1.mid()), 6, True),
                             "bound": fixed(rat(v), 6, mode == "neg"), "bound_float": float(rat(v)),
                             "criterion_holds": ok, "via": via})
        worst = None
        if res:
            pick = max if mode == "neg" else min
            w = pick(res, key=lambda z: rat(z[2]))
            worst = {"value": fixed(rat(w[2]), 15, mode == "neg"), "rounded_6dp": fixed(rat(w[2]), 6, mode == "neg"),
                     "float": float(rat(w[2])), "at_cbar": f"[{Fr(w[1], 2 ** w[0])}, {Fr(w[1] + 1, 2 ** w[0])}]"}
        bis = bisection(f, cbar, mode)
        same = (bis is not None and parts is not None and [(l, i) for l, i, _, _ in bis] == list(parts)
                and all(rat(a[2]) == rat(b[2]) and a[3] == b[3] for a, b in zip(bis, res)))
        branches[name] = {"program_function": "phi0x" if name == "first" else "phi0d",
                          "criterion": ("min(sup F(I), F(m)+r sup|F'(I)|) < 0" if mode == "neg" else "inf F'(I) > 0"),
                          "points_of_cbar": list(points), "n_subintervals": len(res),
                          "points_dyadic": parts is not None, "criterion_holds_all": bool(res) and all(z[4] for z in res),
                          "worst": worst, "bisection_subintervals": None if bis is None else len(bis),
                          "bisection_gives_the_listed_subintervals_and_bounds": bool(same)}
        log(f"{name} branch: {len(res)} subintervals, criterion on all: {branches[name]['criterion_holds_all']}, "
            f"worst {worst}; bisection: {branches[name]['bisection_subintervals']} subintervals, same: {same}")

    R.progress("value at cbar", 3, total)
    vd = U["phi0d"](cbar)
    vx = U["phi0x"](cbar)
    seg_ok = bool(vd.overlaps(U["seg"]))
    checks = {
        "points rise from 0 to 1, subintervals [i/2^l, (i+1)/2^l]": all(b["points_dyadic"] for b in branches.values()),
        "first branch: criterion holds on all 7 subintervals": branches["first"]["n_subintervals"] == 7
        and branches["first"]["criterion_holds_all"],
        "second branch: criterion holds on all 31 subintervals": branches["second"]["n_subintervals"] == 31
        and branches["second"]["criterion_holds_all"],
        "largest upper bound of the first branch <= -1.723": branches["first"]["worst"] is not None
        and Fr(branches["first"]["worst"]["value"]) <= FIRST_MAX_PRINTED,
        "smallest lower bound of the derivative of the second branch >= 0.0216": branches["second"]["worst"] is not None
        and Fr(branches["second"]["worst"]["value"]) >= SECOND_MIN_PRINTED,
        "bisection ends with the listed subintervals and the same bounds": all(
            b["bisection_gives_the_listed_subintervals_and_bounds"] for b in branches.values()),
        "second branch at cbar lies in the branch-and-bound enclosure of the maximum on the segment": seg_ok,
        "regression: upper end of a_0 rounded up to 12 decimals is 3.264414421332": a0_12 == REG_A0_12DP,
    }
    required = list(checks) if not args.smoke else list(checks)[:3]
    ok = all(checks[k] for k in required)

    with open(os.path.join(R.out, "subintervals.csv"), "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["branch", "k", "from_cbar", "to_cbar", "u_from", "u_to", "bound", "criterion_holds", "via"])
        for r in rows:
            w.writerow([r["branch"], r["k"], r["from_cbar"], r["to_cbar"], r["u_from"], r["u_to"], r["bound"],
                        r["criterion_holds"], r["via"]])
    M = {"label": "fixed subdivisions of [0, cbar] for the two branches of the segment entry of a_0",
         "rounding": "upper bounds rounded up, lower bounds rounded down",
         "smoke": args.smoke, "settings": cfg,
         "parameters": {"b": str(IC.PAR[0]), "lambda": str(IC.PAR[1]), "kappa": str(IC.PAR[2]), "N_star": str(IC.PAR[3])},
         "n0_D1": str(n0r["r"]["n0D1_rat"]), "n0_zeta": str(n0r["r"]["n0z_rat"]),
         "cbar": enc(cbar), "a0": enc(U["a0"]), "a0_upper_12dp": a0_12,
         "segment_maximum_branch_and_bound": enc(U["seg"]),
         "second_branch_at_cbar": enc(vd), "first_branch_at_cbar": enc(vx),
         "segment_entry_sqrt_kappa_lambda_times_second_branch_at_cbar": enc(skl * vd),
         "branches": branches, "subintervals": rows,
         "checks": checks, "required_checks": required, "all_checks_hold": ok, "files": ["subintervals.csv"]}
    M["seconds"] = round(time.time() - R.t0, 1)
    M["status"] = "finished" if ok else "failed: a required check does not hold"
    R.dump(M)
    log("subintervals (branch, k, part of cbar, u, bound):")
    for r in rows:
        log(f"  {r['branch']:<6} {r['k']:>2} [{r['from_cbar']:>7}, {r['to_cbar']:>7}]  u in [{r['u_from']:>10}, {r['u_to']:>10}]"
            f"  {r['bound']:>10}  {r['via']}")
    log(f"second branch at cbar in {enc(vd)}; (kappa lambda)^(1/2) times it in {enc(skl * vd)}; "
        f"branch-and-bound maximum on the segment in {enc(U['seg'])}")
    log("checks")
    for k, v in checks.items():
        log("  %-92s %s%s" % (k, "holds" if v else "FAILS", "" if k in required else " (not required)"))
    log(f"all required checks hold: {ok}")
    R.progress("finished", total, total, status=M["status"])
    log(f"finished; status {M['status']}; seconds {M['seconds']}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
