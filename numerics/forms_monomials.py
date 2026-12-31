"""The 30 affine forms and the 46 monomials of the monotonicity condition, with the constants of the theorem.

The monotonicity condition (condition (C6) of sensitivity.py, (E*) in the comments of C_4d.py) writes the six quantities
    Delta#, I#, J_Phi#, J_h#, V_1#, V_2#    (the last four divided by N^(5/2) L^3, L = log N)
as sums of 46 monomials c N^(-a) prod_j (L + xi_j)^(b_j) in 30 affine forms f_j = s_j (L + xi_j). This program lists them
for the parameters of the theorem (b, lambda, kappa, N_*), with the auxiliary constants of the full-precision evaluation
(Euler products and c_Lambda cut at 10^8, quadrature with 200000 subintervals) and with the bound a_0 of
sensitivity_common.make_lemma_iplus (a_0 <= 3.264414421332). The expansion is the one of C_4d.build_Q, evaluated through
sensitivity_common.C_at_x0, the same chain as for the constant C.

Numbering. The forms are f_1, ..., f_30: f_1..f_11 are the base forms B1..B11 of C_4d.py, f_12..f_30 the merged forms
M1..M19. The monomials are numbered 1..46 in the order Delta#, I#, J_Phi#, J_h#, V_1#, V_2# (program names s, i, JZn, JHn,
B1n, B2n). In the column "factors", f_j stands for the normalized factor L + xi_j; the slopes s_j are contained in c.

Output (run folder):
  forms.csv       form, program name, slope s, xi (enclosure), xi rounded down to 4 decimals, xi >= 2 log kappa,
                  positive at L_* = log N_*
  monomials.csv   number, quantity, a, factors, c (enclosure), c rounded up to 6 significant digits, margin
                  a - sum_{b_j > 0} b_j / (L_* + xi_j) (enclosure), margin rounded down to 4 decimals, index of the same
                  monomial in lean/Goldbach/Cert/BoxEstar.lean
  metrics.json, log.txt, command.txt, seeds.txt, env.txt, progress.txt
Every lower end is rounded down and every upper end is rounded up. Monomial 12 is i_0^+ / L with i_0^+ = max(i_0, 0) = 0.

Checks (exit code 0 iff all hold): 30 forms and 46 monomials with 10, 13, 3, 15, 2, 3 monomials per quantity; every
coefficient c >= 0; every form has positive slope and is positive at L_*; xi_j >= 2 log kappa for every form (equality
for f_4 by definition); every monomial with a > 0 has a positive margin at L_*; (i) a = 0 or a >= 1/4, and no positive
exponent if a = 0, (ii) the positive exponents sum to at most 5; the 46 monomials have the same quantity, a, forms and
exponents as the list monoData0..monoData45 in BoxEstar.lean, in the same order, and every xi_j is at least the lower
bound c^lo of the same form proved in lean/Goldbach/Cert/EstarForms.lean; the regression of the constant C at the
parameters of the theorem (upper end 1553202849607/500000000000).

Run from the repository root (about 30 s):
  python -B numerics/forms_monomials.py --out out/forms_monomials --seed 0
Quick test (coarse settings, values not meant for use):
  python -B numerics/forms_monomials.py --smoke --out out/forms_monomials_smoke
"""
import argparse
import csv
import hashlib
import math
import os
import re
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sensitivity_common as IC  # noqa: E402
import C_lean_sensitivity as CL  # noqa: E402
import constants_4d_pre as c  # noqa: E402

A, ZERO = IC.A, IC.ZERO
REPO = os.path.dirname(IC.NUM)
LEAN = os.path.join(REPO, "lean", "Goldbach", "Cert")
LEAN_FILES = ("BoxEstar.lean", "EstarForms.lean")

ap = argparse.ArgumentParser(description="forms and monomials of the monotonicity condition")
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0, help="recorded only; the program is deterministic")
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--progress", default=None, help="progress file (default: <out>/progress.txt)")
args = ap.parse_args()

QORDER = (("s", "Delta#"), ("i", "I#"), ("JZn", "J_Phi#"), ("JHn", "J_h#"), ("B1n", "V_1#"), ("B2n", "V_2#"))
COUNTS = {"s": 10, "i": 13, "JZn": 3, "JHn": 15, "B1n": 2, "B2n": 3}


# ------------------------------------------------------------------ directed decimal output
def lo_fr(x):
    r = c.exact_rat(A(x).lower())
    return Fr(int(r.p), int(r.q))


def hi_fr(x):
    r = c.exact_rat(A(x).upper())
    return Fr(int(r.p), int(r.q))


def fixed(q, k, up):
    """q rounded to k decimals, upward (up=True) or downward, as a decimal string"""
    n = q.numerator * 10 ** k
    n = -((-n) // q.denominator) if up else n // q.denominator
    sg = "-" if n < 0 else ""
    n = abs(n)
    return f"{sg}{n // 10 ** k}.{n % 10 ** k:0{k}d}"


def sig(q, digits, up):
    """q rounded to `digits` significant digits, upward (up=True) or downward, as a plain decimal string"""
    if q == 0:
        return "0"
    a = abs(q)
    e = math.floor(math.log10(a.numerator) - math.log10(a.denominator))
    while Fr(10) ** e > a:
        e -= 1
    while Fr(10) ** (e + 1) <= a:
        e += 1
    k = digits - 1 - e  # number of decimals
    if k >= 0:
        return fixed(q, k, up)
    s = Fr(10) ** (-k)
    n = q / s
    n = -((-n.numerator) // n.denominator) if up else n.numerator // n.denominator
    return str(n * 10 ** (-k))


def enc(x, k=15):
    """enclosure [lower end rounded down, upper end rounded up], k decimals"""
    return [fixed(lo_fr(x), k, False), fixed(hi_fr(x), k, True)]


def frac_str(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def paper_form(name):
    """B1..B11 -> f1..f11, M1..M19 -> f12..f30"""
    k = int(name[1:])
    return k if name[0] == "B" else 11 + k


# ------------------------------------------------------------------ Lean files
def parse_lean_monomials():
    txt = open(os.path.join(LEAN, "BoxEstar.lean"), encoding="utf-8").read()
    docs = re.findall(r"/-- Monomial (\d+) of `(\w+)`: `a = ([^`]+)`, forms \[([^\]]*)\]\. -/\s*"
                      r"noncomputable def monoData(\d+) : List \(ℝ × ℝ\) := \[([^\]]*)\]", txt)
    out = []
    for k, q, a, forms, k2, data in docs:
        assert k == k2
        fl = [f.strip() for f in forms.split(",") if f.strip()]
        pairs = re.findall(r"\((-?[\d ]+(?:/ ?[\d ]+)?), (-?[\d ]+(?:/ ?[\d ]+)?)\)", data)
        pr = [(Fr(p.replace(" ", "")), Fr(cl.replace(" ", ""))) for p, cl in pairs]
        out.append({"k": int(k), "q": q, "a": Fr(a.replace(" ", "")), "forms": fl, "pairs": pr})
    return out


def parse_lean_clo():
    """lower bounds c^lo <= c_X of the forms proved in EstarForms.lean (theorem X_clo)"""
    txt = open(os.path.join(LEAN, "EstarForms.lean"), encoding="utf-8").read()
    out = {}
    for name, val in re.findall(r"theorem (\w+)_clo : \(\((-?[\d ]+(?:/ ?[\d ]+)?) : ℝ\)\) ≤ c\1", txt):
        out[name] = Fr(val.replace(" ", ""))
    return out


def sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ------------------------------------------------------------------ main
def main():
    R = IC.Run("forms_monomials", args.out, args.progress, args.seed, args.smoke, [os.path.abspath(__file__)])
    log = R.log
    cfg = IC.COARSE if args.smoke else IC.FULL
    R.progress("auxiliary constants", 0, 3)
    log(f"forms and monomials of the monotonicity condition; smoke={args.smoke}; settings {cfg}")
    log("ROUNDING: every lower end is rounded down and every upper end is rounded up")
    CL.PROG = None
    K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
    n0r = CL.n0_tol(cfg["tol0"], log)
    R.progress("expansion", 1, 3)
    ev = IC.C_at_x0(IC.PAR, IC.X0_TAB, K, n0r["n0"], cfg["tolU"])
    fm, Qs = ev["fm"], ev["Qs"]
    C_rat = str(c.dec_up(ev["C"], 12))
    regression = C_rat == IC.REG_FULL
    Ns = A(IC.PAR[3])
    Ls = Ns.log()
    two_log_kap = 2 * A(IC.PAR[2]).log()
    log(f"C in {ev['C']} -> upper end {C_rat} (record {IC.REG_FULL}: {regression}); conditions {ev['cond']}")
    log(f"a_1 in {enc(ev['a1'])}; a_0 in {enc(ev['a0'])}; i_0 in {enc(ev['i0'])}; L_* in {enc(Ls)}; "
        f"2 log kappa in {enc(two_log_kap)}")

    # ---- forms
    forms = []
    for fid, (name, s, xi) in enumerate(fm.reg):
        j = paper_form(name)
        forms.append({"form": f"f{j}", "j": j, "program_name": name, "s": enc(s), "xi": enc(xi),
                      "xi_rounded_down_4dp": fixed(lo_fr(xi), 4, False),
                      "slope_positive": bool(s > 0), "positive_at_L_star": bool(Ls + xi > 0),
                      "xi_ge_2logkappa": bool(xi >= two_log_kap) or name == "B4"})
    assert [f["j"] for f in forms] == list(range(1, 31)), "unexpected order of the forms"

    # ---- monomials
    monos = []
    k = 0
    for qn, qname in QORDER:
        for (e, fs), g in Qs[qn].t.items():
            k += 1
            gam = g
            msum = ZERO
            facs, facs_prog = [], []
            for fid, b in fs:
                name, si, xi = fm.reg[fid]
                gam = gam * (si ** A(b))
                j = paper_form(name)
                facs.append(f"f{j}" if b == 1 else f"f{j}^{frac_str(b)}")
                facs_prog.append(f"{name}^{frac_str(b)}")
                if b > 0:
                    msum += A(b) / (Ls + xi)
            a = -e
            margin = A(a) - msum
            posexp = sum((b for _, b in fs if b > 0), Fr(0))
            is_zero = bool(gam == 0)
            monos.append({"k": k, "quantity": qname, "program_quantity": qn, "a": frac_str(a), "a_fr": a,
                          "factors": " ".join(facs) if facs else "1", "factors_program": " ".join(facs_prog),
                          "forms_and_exponents": [(fm.reg[fid][0], b) for fid, b in fs],
                          "c": enc(gam), "c_upper_6sig_up": ("0" if is_zero else sig(hi_fr(gam), 6, True)),
                          "c_is_zero": is_zero, "c_nonnegative": bool(gam.lower() >= 0),
                          "margin": enc(margin, 12), "margin_rounded_down_4dp": fixed(lo_fr(margin), 4, False),
                          "margin_positive": bool(margin > 0), "pos_exponent_sum": frac_str(posexp),
                          "hand_i": bool((a == 0 and posexp == 0) or a >= Fr(1, 4)), "hand_ii": bool(posexp <= 5)})
    counts = {qn: sum(1 for m in monos if m["program_quantity"] == qn) for qn, _ in QORDER}
    log(f"forms {len(forms)}; monomials {len(monos)}; per quantity {counts}")

    # ---- Lean files
    R.progress("comparison with the Lean certificate", 2, 3)
    lean = parse_lean_monomials()
    struct_ok = len(lean) == len(monos)
    mism = []
    for m in monos:
        mine = sorted((nm, b) for nm, b in m["forms_and_exponents"])
        cand = [L for L in lean if L["q"] == m["program_quantity"] and L["a"] == m["a_fr"]
                and sorted(zip(L["forms"], [p[0] for p in L["pairs"]])) == mine]
        if len(cand) != 1:
            mism.append({"k": m["k"], "candidates": len(cand)})
            struct_ok = False
            m["lean_index"] = None
        else:
            m["lean_index"] = cand[0]["k"]
    same_order = all(m["lean_index"] == m["k"] - 1 for m in monos)
    clo = parse_lean_clo()
    for f in forms:
        v = clo.get(f["program_name"])
        f["c_lo_lean"] = None if v is None else frac_str(v)
        f["xi_ge_c_lo_lean"] = None if v is None else bool(fm.reg[f["j"] - 1][2] >= A(v))
    clo_ok = len(clo) == len(forms) and all(f["xi_ge_c_lo_lean"] is True for f in forms)

    # ---- checks
    a_pos = [m for m in monos if m["a_fr"] > 0]
    smallest = min(a_pos, key=lambda m: Fr(m["margin"][0]))
    checks = {
        "30 forms and 46 monomials": len(forms) == 30 and len(monos) == 46,
        "monomials per quantity 10, 13, 3, 15, 2, 3": counts == COUNTS,
        "every coefficient c >= 0": all(m["c_nonnegative"] for m in monos),
        "every form has positive slope and is positive at L_*": all(f["slope_positive"] and f["positive_at_L_star"] for f in forms),
        "xi >= 2 log kappa for every form (equality for f4)": all(f["xi_ge_2logkappa"] for f in forms),
        "every monomial with a > 0 has a positive margin at L_*": all(m["margin_positive"] for m in a_pos),
        "(i) a = 0 without positive exponent, or a >= 1/4": all(m["hand_i"] for m in monos),
        "(ii) positive exponents sum to at most 5": all(m["hand_ii"] for m in monos),
        "same monomials as BoxEstar.lean, same order": struct_ok and same_order,
        "xi >= c^lo of EstarForms.lean for every form": clo_ok,
    }
    if not args.smoke:
        checks["regression: upper end of C equals 1553202849607/500000000000"] = regression
    ok = all(checks.values())

    # ---- files
    with open(os.path.join(R.out, "forms.csv"), "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["form", "program_name", "s_lower", "s_upper", "xi_lower", "xi_upper", "xi_rounded_down_4dp",
                    "xi_ge_2logkappa", "positive_at_L_star", "c_lo_lean"])
        for f in forms:
            w.writerow([f["form"], f["program_name"], f["s"][0], f["s"][1], f["xi"][0], f["xi"][1], f["xi_rounded_down_4dp"],
                        f["xi_ge_2logkappa"], f["positive_at_L_star"], f["c_lo_lean"]])
    with open(os.path.join(R.out, "monomials.csv"), "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["k", "quantity", "program_quantity", "a", "factors", "factors_program", "c_lower", "c_upper",
                    "c_upper_6sig_up", "margin_lower", "margin_upper", "margin_rounded_down_4dp", "pos_exponent_sum",
                    "lean_index"])
        for m in monos:
            w.writerow([m["k"], m["quantity"], m["program_quantity"], m["a"], m["factors"], m["factors_program"],
                        m["c"][0], m["c"][1], m["c_upper_6sig_up"], m["margin"][0], m["margin"][1],
                        m["margin_rounded_down_4dp"], m["pos_exponent_sum"], m["lean_index"]])
    for m in monos:
        m.pop("a_fr")
        m["forms_and_exponents"] = [[nm, frac_str(b)] for nm, b in m["forms_and_exponents"]]
    M = {"label": "the 30 affine forms and 46 monomials of the monotonicity condition at the parameters of the theorem",
         "rounding": "every lower end is rounded down and every upper end is rounded up",
         "smoke": args.smoke, "settings": cfg,
         "parameters": {"b": str(IC.PAR[0]), "lambda": str(IC.PAR[1]), "kappa": str(IC.PAR[2]), "N_star": str(IC.PAR[3])},
         "C_upper_rational_12dp": C_rat, "regression_C_equals_record": regression, "conditions_C1_C7": ev["cond"],
         "a1": enc(ev["a1"]), "a0": enc(ev["a0"]), "i0": enc(ev["i0"]), "i0_negative": bool(ev["i0"] < 0),
         "i0_6dp": [fixed(lo_fr(ev["i0"]), 6, False), fixed(hi_fr(ev["i0"]), 6, True)],
         "L_star": enc(Ls), "two_log_kappa": enc(two_log_kap),
         "n_forms": len(forms), "n_monomials": len(monos), "counts_per_quantity": counts,
         "smallest_margin_a_positive": {"k": smallest["k"], "margin": smallest["margin"],
                                        "rounded_down_4dp": smallest["margin_rounded_down_4dp"]},
         "zero_coefficients": [m["k"] for m in monos if m["c_is_zero"]],
         "lean_files_sha256": {f"lean/Goldbach/Cert/{n}": sha(os.path.join(LEAN, n)) for n in LEAN_FILES},
         "lean_monomials": len(lean), "lean_mismatches": mism, "lean_same_order": same_order,
         "lean_c_lo_parsed": len(clo), "checks": checks, "all_checks_hold": ok,
         "forms": forms, "monomials": monos, "files": ["forms.csv", "monomials.csv"]}
    M["seconds"] = round(time.time() - R.t0, 1)
    M["status"] = "finished" if ok else "failed: a check does not hold"
    R.dump(M)
    log("smallest margin for a > 0: monomial %d, %s (rounded down %s)" % (smallest["k"], smallest["margin"],
                                                                       smallest["margin_rounded_down_4dp"]))
    log("forms (f_j, program name, xi rounded down to 4 decimals):")
    for f in forms:
        log(f"  {f['form']:>4} {f['program_name']:>4} {f['xi_rounded_down_4dp']:>9}")
    log("monomials (k, quantity, a, factors, c rounded up to 6 significant digits, margin rounded down to 4 decimals):")
    for m in monos:
        log(f"  {m['k']:>2} {m['quantity']:<7} {m['a']:>4} {m['factors']:<34} {m['c_upper_6sig_up']:>12} "
            f"{m['margin_rounded_down_4dp']:>7}")
    log("checks")
    for kk, v in checks.items():
        log("  %-66s %s" % (kk, "holds" if v else "FAILS"))
    log(f"all checks hold: {ok}")
    R.progress("finished", 3, 3, status=M["status"])
    log(f"finished; status {M['status']}; seconds {M['seconds']}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
