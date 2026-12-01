"""paper_numbers_v4: numbers for the [TODO-NUM] places of paper draft v4 (Version 1.3: C = 22/5, kappa = 3773/10000, A6-natural).

Inputs (read only; sha256 recorded):
  results/4d_C_A6sharp/20261127-153308/metrics.json   (full-precision enclosures at the selected point)
  results/faz5_const44/20261127-164331/                (Lean run of Version 1.3: bounds.json, gen_estar report, build log, env)
  code/lean/Goldbach/Cert/SharpBounds.lean, Close2cBasic.lean (statements of enc_* and bmorEll_eq_ellD1; sha compared with
  the const44 env.txt, so that the parsed text is the one that was compiled there)
New computation:
  (R) the independent program code/numerics/independent/C_recheck_A6sharp.py is run as a subprocess into <out>/recheck;
  [1] s#, i#, j#, b# (N_*), i_0 and its sign, C_lead (paper s3_outline.tex eq:Clead), C - C_lead and shares, share of B_1;
  [2] non-vacuity 22/5 * X0^{1/2} (log X0)^3 and its ratio to X0/2;
  [3] recheck vs main (C upper bounds, a_0, a_1, K);
  [4] Appendix A: L_0 and smallest A7 margin among the non-trivial monomials (exact rationals);
  [5] bmorEll_eq_ellD1: statement and #print axioms from the const44 Lean build log.
All interval arithmetic with python-flint arb (200 bit); recorded rational enclosures enter as exact intervals; decimal output
rounded outward.

Usage (project root):
  <data>/venv/Scripts/python.exe -B code/numerics/paper_numbers_v4.py --out results/paper_numbers_v4/<ts> --seed 0
  smoke: add --smoke (recheck with cut 10^4; output must then not be used for claims)
Deterministic; the seed is recorded only.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import time
from datetime import datetime
from fractions import Fraction

import flint
from flint import arb, ctx

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = {
    "main": "results/4d_C_A6sharp/20261127-153308/metrics.json",
    "lean_metrics": "results/faz5_const44/20261127-164331/metrics.json",
    "lean_bounds": "results/faz5_const44/20261127-164331/gen_all/bounds.json",
    "lean_estar": "results/faz5_const44/20261127-164331/gen_estar/gen_estar_report.json",
    "lean_build_log": "results/faz5_const44/20261127-164331/build_log.txt",
    "lean_print_axioms": "results/faz5_const44/20261127-164331/print_axioms.txt",
    "lean_env": "results/faz5_const44/20261127-164331/env.txt",
    "lean_SharpBounds": "code/lean/Goldbach/Cert/SharpBounds.lean",
    "lean_Close2cBasic": "code/lean/Goldbach/Cert/Close2cBasic.lean",
}
CODE = ["code/numerics/paper_numbers_v4.py", "code/numerics/independent/C_recheck_A6sharp.py",
        "code/numerics/independent/C_recheck.py"]
PREC = 200
C_A = Fraction(22, 5)
PROG = None
T0 = time.time()


def p(rel):
    return os.path.join(ROOT, rel)


def sha(rel):
    with open(p(rel), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def q(s):
    fr = Fraction(s)
    return arb(fr.numerator) / arb(fr.denominator)


def iv(pair):
    return q(pair[0]).union(q(pair[1]))


def _dec(i, digits):
    neg = i < 0
    s = str(abs(i)).rjust(digits + 1, "0")
    return ("-" if neg else "") + s[:-digits] + "." + s[-digits:]


def out_iv(x, digits=12):
    """outward-rounded decimal enclosure of the arb x (for wide unions the arb radius rounding makes this loose;
    see frac_dec for exact rationals)."""
    s = 10 ** digits
    lo = (x.lower() * s).floor()
    hi = (x.upper() * s).ceil()
    lo_i = int(lo.lower().mid().unique_fmpz()) - (0 if lo.rad() == 0 else 1)
    hi_i = int(hi.upper().mid().unique_fmpz()) + (0 if hi.rad() == 0 else 1)
    return {"lower": str(Fraction(lo_i, s)), "upper": str(Fraction(hi_i, s)),
            "lower_dec": _dec(lo_i, digits), "upper_dec": _dec(hi_i, digits), "arb": x.str(20)}


def frac_dec(fr, digits, round_up):
    """exact decimal rounding of a rational (up or down); avoids the radius loss of arb unions on wide intervals."""
    sc = 10 ** digits
    num = fr.numerator * sc
    i = -((-num) // fr.denominator) if round_up else num // fr.denominator
    return _dec(i, digits)


def progress(stage, done, total, status="calisiyor"):
    if PROG is None:
        return
    now = time.time()
    frac = done / total if total else 1.0
    eta = datetime.fromtimestamp(T0 + (now - T0) / frac).strftime("%Y-%m-%d %H:%M:%S") if 0 < frac < 1 else "-"
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: paper_numbers_v4\nasama: {stage}\nbiten/toplam: {done}/{total} ({100 * frac:.0f}%)\n"
                f"baslangic: {datetime.fromtimestamp(T0).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"TAHMIN bitis (asama sayisina gore): {eta}\ndurum: {status}\n")


def parse_enc(text, name):
    m = re.search(r"theorem enc_" + name + r"\b[^:]*(?:\([^)]*\)\s*)*:\s*Enc \(?" + name +
                  r"(?: I)?\)? \(([-0-9/ ]+) : ℝ\) \(([-0-9/ ]+) : ℝ\)", text)
    if not m:
        return None
    return [m.group(1).replace(" ", ""), m.group(2).replace(" ", "")]


def main():
    global PROG
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--progress", default="results/_progress/paper_numbers_v4.txt")
    ap.add_argument("--smoke", action="store_true")
    a = ap.parse_args()
    ctx.prec = PREC
    out_dir = p(a.out)
    os.makedirs(out_dir, exist_ok=True)
    PROG = p(a.progress)
    os.makedirs(os.path.dirname(PROG), exist_ok=True)
    logf = open(os.path.join(out_dir, "log.txt"), "w", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    with open(os.path.join(out_dir, "command.txt"), "w", encoding="utf-8") as f:
        f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
    with open(os.path.join(out_dir, "seeds.txt"), "w", encoding="utf-8") as f:
        f.write(f"seed {a.seed} (deterministic; recorded only; also passed to the recheck subprocess)\n")
    with open(os.path.join(out_dir, "env.txt"), "w", encoding="utf-8") as f:
        f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
                f"python-flint {flint.__version__}\narb prec (this script) {PREC}\n--- code sha256\n")
        for c in CODE:
            f.write(f"{sha(c)} *{c}\n")
        f.write("--- input sha256\n")
        for k, v in SRC.items():
            f.write(f"{sha(v)} *{v}\n")
    out = {"experiment": "paper_numbers_v4", "seed": a.seed, "smoke": a.smoke, "arb_prec_bits": PREC,
           "inputs": {k: {"path": v, "sha256": sha(v)} for k, v in SRC.items()},
           "code_sha256": {c: sha(c) for c in CODE}}
    TOT = 6

    # ---------------- (R) independent recheck subprocess
    progress("recheck (C_recheck_A6sharp.py)", 0, TOT)
    rdir = os.path.join(out_dir, "recheck")
    cmd = [sys.executable, "-B", p("code/numerics/independent/C_recheck_A6sharp.py"), "--out", rdir, "--seed",
           str(a.seed), "--progress", p("results/_progress/C_recheck_A6sharp.txt")] + (["--smoke"] if a.smoke else [])
    log("[R] " + " ".join(cmd))
    t = time.time()
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    with open(os.path.join(rdir, "stdout.txt"), "w", encoding="utf-8") as f:
        f.write(r.stdout)
    with open(os.path.join(rdir, "stderr.txt"), "w", encoding="utf-8") as f:
        f.write(r.stderr)
    log(f"[R] exit {r.returncode} in {time.time() - t:.1f}s")
    out["recheck_run"] = {"exit": r.returncode, "seconds": round(time.time() - t, 1), "dir": os.path.relpath(rdir, ROOT)}
    if r.returncode != 0:
        progress("recheck", 0, TOT, status="basarisiz: recheck exit != 0")
        json.dump(out, open(os.path.join(out_dir, "metrics.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
        sys.exit(1)
    R = json.load(open(os.path.join(rdir, "metrics.json"), encoding="utf-8"))
    RM = R["metrics"]

    def rarb(key):
        return arb(RM[key]["arb"])

    M = json.load(open(p(SRC["main"]), encoding="utf-8"))
    res = M["result"]
    LB = json.load(open(p(SRC["lean_bounds"]), encoding="utf-8"))
    LM = json.load(open(p(SRC["lean_metrics"]), encoding="utf-8"))
    lean_env = open(p(SRC["lean_env"]), encoding="utf-8").read()

    def lean_src_ok(rel):
        short = rel.replace("code/lean/", "")
        m = re.search(r"([0-9a-f]{64}) \*" + re.escape(short), lean_env)
        return {"sha256_now": sha(rel), "sha256_in_const44_env": m.group(1) if m else None,
                "same_as_compiled_in_const44": bool(m and m.group(1) == sha(rel))}

    # ---------------- [1] sharp quantities, i0, C_lead, B1 share
    progress("[1] sharp quantities, i0, C_lead, B1", 1, TOT)
    sb_text = open(p(SRC["lean_SharpBounds"]), encoding="utf-8").read()
    enc = {n: parse_enc(sb_text, n) for n in ("s", "i", "j", "b", "i0", "Kp")}
    s_, i_, j_, b_ = iv(res["s_sharp"]), iv(res["i_sharp"]), iv(res["j_sharp"]), iv(res["b_sharp"])
    i0 = iv(res["i0"])
    Kp = iv(res["K_plus_star"])
    sharp = {}
    for nm, key, rk, lk in (("s_sharp", "s_sharp", "s_sharp", "s"), ("i_sharp", "i_sharp", "i_sharp", "i"),
                            ("j_sharp", "j_sharp", "j_sharp", "j"), ("b_sharp", "b_sharp", "b_sharp", "b"),
                            ("i0", "i0", "i0", "i0"), ("K_plus_star", "K_plus_star", "K_plus_star", "Kp")):
        e = enc.get(lk)
        sharp[nm] = {
            "full_precision_interval": res[key], "full_precision_dec": out_iv(iv(res[key]), 12),
            "recheck_arb": RM[rk]["arb"],
            "recheck_minus_full_precision_mid": float((rarb(rk) - iv(res[key])).mid()),
            "lean_enc": e, "lean_enc_dec": (out_iv(iv(e), 12) if e else None),
            "lean_enc_exact_dec": ({"lower_dec_down": frac_dec(Fraction(e[0]), 12, False),
                                    "upper_dec_up": frac_dec(Fraction(e[1]), 12, True)} if e else None),
            "lean_bounds_json": ({"lo": LB["def." + lk]["lo"], "hi": LB["def." + lk]["hi"]} if "def." + lk in LB else None),
            "lean_enc_equals_bounds_json": (bool(e and "def." + lk in LB and Fraction(e[0]) == Fraction(LB["def." + lk]["lo"])
                                                 and Fraction(e[1]) == Fraction(LB["def." + lk]["hi"]))),
        }
    i0_neg_full = bool(i0 < 0)
    i0_neg_recheck = bool(rarb("i0") < 0)
    i0_neg_lean = bool(enc["i0"] is not None and Fraction(enc["i0"][1]) < 0)
    out["1_sharp"] = {
        "point": res["selected_parameters"], "values": sharp,
        "i0_negative_full_precision": i0_neg_full, "i0_negative_recheck": i0_neg_recheck,
        "i0_negative_lean_enc_upper": i0_neg_lean, "i0_plus_full_precision": res["i_terms"]["i0+/L"],
        "lean_SharpBounds_source": lean_src_ok(SRC["lean_SharpBounds"]),
        "lean_print_axioms_enc": [l.strip() for l in open(p(SRC["lean_print_axioms"]), encoding="utf-8")
                                  if re.search(r"Sharp\.enc_(s|i|j|b|i0|Kp)'", l)],
        "note": "full precision: 4d_C_A6sharp result.* (P = 10^8, quadrature); Lean: theorem statements enc_* in "
                "SharpBounds.lean (Lean-certified inputs, P = 10^4, c_Lambda <= 16, z0 <= 77/4, A0 = 186/25)",
    }
    log(f"[1] s#={sharp['s_sharp']['full_precision_dec']['upper_dec']} i#={sharp['i_sharp']['full_precision_dec']['upper_dec']} "
        f"j#={sharp['j_sharp']['full_precision_dec']['upper_dec']} b#={sharp['b_sharp']['full_precision_dec']['upper_dec']} "
        f"i0 in [{sharp['i0']['full_precision_dec']['lower_dec']}, {sharp['i0']['full_precision_dec']['upper_dec']}] "
        f"neg: full {i0_neg_full} recheck {i0_neg_recheck} lean {i0_neg_lean}; lean enc {enc}")

    lam = q(res["selected_parameters"]["lambda"])
    F1, F2, F3 = iv(res["F1"]), iv(res["F2"]), iv(res["F3"])
    eta = iv(res["eta_star"])
    a1 = iv(M["lemma_U"]["a1"])
    C_main = iv(res["C_interval"])
    pref = F1 * F2 * F3 / (1 - eta) ** 2
    Klead = lam * a1 ** 2 / 4
    Clead = pref * Klead
    Nterm = iv(res["N_star_term"])
    rest = pref * (Kp - Klead)
    out["1_C_lead"] = {
        "formula": "C_lead = F1*F2*(1-eta_*)^{-2}*F3*lambda*a1^2/4 (paper s3_outline.tex eq:Clead)",
        "prefactor_F1F2F3_over_(1-eta)^2": out_iv(pref),
        "check_prefactor_vs_main_key": res["prefactor_F1F2F3_over_(1-eta)^2"],
        "K_lead_lambda_a1^2/4": out_iv(Klead), "check_K_lead_vs_main_key": res["K_leading_a1^2_lam/4"],
        "C_lead": out_iv(Clead),
        "C_minus_C_lead": out_iv(C_main - Clead),
        "split.N_star_term": out_iv(Nterm),
        "split.rest_prefactor_times_(K_plus_star-K_lead)": out_iv(rest),
        "split.sum_minus_(C-C_lead)": out_iv(Nterm + rest - (C_main - Clead)),
        "C_over_C_lead": out_iv(C_main / Clead),
        "share_C_lead_in_C": out_iv(Clead / C_main),
        "share_N_star_term_in_C": out_iv(Nterm / C_main),
        "share_rest_in_C": out_iv(rest / C_main),
        "K_plus_star_over_K_lead": out_iv(Kp / Klead), "check_K_over_leading_vs_main_key": res["K_over_leading"],
        "recheck_C_lead": out_iv(rarb("diag_C_lead=F1F2F3(1-eta)^-2*a1^2*lam/4")),
        "note": "diagnostic at the Table-1 point (kappa = 3773/10000), full precision; not a bound used in Theorem A",
    }
    log(f"[1] C_lead in {Clead.str(15)}; C - C_lead in {(C_main - Clead).str(12)}; share {(Clead / C_main).str(8)}; "
        f"recheck C_lead {rarb('diag_C_lead=F1F2F3(1-eta)^-2*a1^2*lam/4').str(12)}")

    B1 = iv(res["b_terms"]["B_1"])
    B2 = iv(res["b_terms"]["B_2"])
    K_noB1 = (s_ * i_.sqrt() + j_ + B2) ** 2
    shK = 1 - K_noB1 / Kp
    shC = pref * (Kp - K_noB1) / C_main
    out["1_B1_share"] = {
        "definition": "share = 1 - K(B_1 term removed from b#)/K^+_* ; in C: prefactor*(K - K_without_B1)/C (diagnostic)",
        "B1_term_in_b_sharp": res["b_terms"]["B_1"], "B2_term_in_b_sharp": res["b_terms"]["B_2"],
        "share_B1_in_K": out_iv(shK, 6), "share_B1_in_C": out_iv(shC, 6),
        "main_run_key_4d-15.lower_order_shares.b.B_1": M["4d-15"]["lower_order_shares"]["b.B_1"],
        "recheck_share_B1_in_K": RM["diag_share_B1_in_K"]["arb"], "recheck_share_B1_in_C": RM["diag_share_B1_in_C"]["arb"],
    }
    log(f"[1] B1 share in K {shK.str(6)}, in C {shC.str(6)} (recheck {RM['diag_share_B1_in_K']['arb']}, "
        f"{RM['diag_share_B1_in_C']['arb']})")

    # ---------------- [2] non-vacuity
    progress("[2] non-vacuity", 2, TOT)
    X0 = arb(4) * arb(10) ** 18
    val = q(C_A) * X0.sqrt() * X0.log() ** 3
    ratio = val / (X0 / 2)
    out["2_nonvacuity"] = {"C": "22/5", "X0": "4*10^18", "bound_at_X0": out_iv(val, 3), "X0/2": "2000000000000000000",
                           "ratio_to_X0/2": out_iv(ratio, 15), "ratio_lt_1": bool(ratio < 1),
                           "check_main_ratio_key_(C_main)": res["nonvacuity_ratio_C_sqrtX0_logX0^3_over_X0/2"]}
    log(f"[2] 4.4*X0^1/2 log^3 = {val.str(15)}; ratio {ratio.str(15)}")

    # ---------------- [3] recheck vs main
    progress("[3] recheck vs main", 3, TOT)
    C_main_rat = q(res["C_rational_upper"])
    C_re = rarb("C")
    C_re_up = arb(repr(R["rigorous_upper_bound_C"]))
    a0_main = iv(M["lemma_U"]["A6sharp"]["a0_natural"])
    out["3_recheck"] = {
        "recheck_dir": os.path.relpath(rdir, ROOT), "recheck_smoke": a.smoke,
        "C_main_interval": res["C_interval"], "C_main_rational_upper": res["C_rational_upper"],
        "C_recheck_arb": RM["C"]["arb"], "C_recheck_rigorous_upper_bound": R["rigorous_upper_bound_C"],
        "C_recheck_dec": out_iv(C_re, 12),
        "C_main_minus_C_recheck": out_iv(C_main - C_re, 12),
        "relative_difference_(main-recheck)/main": out_iv((C_main - C_re) / C_main, 12),
        "abs_relative_difference_lt_1e-6": bool(abs(((C_main - C_re) / C_main).mid()) < arb("1e-6")),
        "both_le_22/5": bool(C_main_rat <= q(C_A) and C_re_up <= q(C_A)),
        "a0_natural_main": M["lemma_U"]["A6sharp"]["a0_natural"], "a0_natural_recheck": RM["a0"]["arb"],
        "a0_main_minus_recheck": out_iv(a0_main - rarb("a0"), 12),
        "a0_old_recheck": RM["U_a0_old_A6sp"]["arb"], "a0_old_main": M["lemma_U"]["A6sharp"]["a0_old_same_point"],
        "a1_main": M["lemma_U"]["a1"], "a1_recheck": RM["a1"]["arb"],
        "K_main": res["K_plus_star"], "K_recheck": RM["K_plus_star"]["arb"],
        "n0D1_main_used": M["n0"]["n0_D1_used"], "n0D1_recheck": RM["n0_D1"]["arb"],
        "n0zeta_main_used": M["n0"]["n0_zeta_used"], "n0zeta_recheck": RM["n0_zeta"]["arb"],
        "z0_main": M["constants"]["z0"], "z0_recheck": RM["z0"]["arb"],
        "J10_main": M["constants"]["J10"], "J10_recheck": RM["J1(0)"]["arb"],
        "a0_active_entry_recheck": R["extra"]["lemmaU_a0_natural_active_entry"],
        "phi0_natural_argmax_u_recheck": R["extra"]["lemmaU_phi0_natural_argmax_u_approx"],
        "settings": {"recheck": {k: R["parameters"][k] for k in ("q1", "t1", "x_star", "t1_zeta", "arb_prec_bits", "P",
                                                                  "M_cLambda", "kappa")},
                     "main": {"q1_t1_xstar": res["selected_parameters"]["q1_t1_xstar"],
                              "t1_zeta": res["selected_parameters"]["t1_zeta"], "prec_bits": M["meta"]["prec_bits"],
                              "P": res["selected_parameters"]["P"]}},
        "independence_note": "C_recheck_A6sharp.py = C_recheck.py (written from the notes) + kappa 3773/10000 + a0 from "
                             "lemmas_4c_part4.md §2/§4; author of the A6-natural part had read C_4d_A6sharp.py earlier in "
                             "the same session (independence of that part is by construction from the notes, not by isolation)",
    }
    log(f"[3] C main {res['C_rational_upper']} recheck {RM['C']['arb']} rel diff "
        f"{out['3_recheck']['relative_difference_(main-recheck)/main']['arb']}")

    # ---------------- [4] A7 margins
    progress("[4] A7 margins", 4, TOT)
    ER = json.load(open(p(SRC["lean_estar"]), encoding="utf-8"))
    L0 = Fraction(30)
    forms_lo = {k: Fraction(v["c_lo"]) for k, v in ER["forms"].items()}
    rows = []
    for mono, a7 in zip(ER["monomials"], ER["a7"]):
        assert mono["index"] == a7["index"]
        av = Fraction(mono["a"])
        ssum = sum((Fraction(bj) / (L0 + forms_lo[f]) for f, bj in mono["forms"] if Fraction(bj) > 0), Fraction(0))
        npos = sum(1 for f, bj in mono["forms"] if Fraction(bj) > 0)
        rows.append({"index": mono["index"], "Q": mono["Q"], "a": str(av), "n_positive_exponents": npos,
                     "sum_recomputed": str(ssum), "sum_recorded": a7["sum"], "sum_match": ssum == Fraction(a7["sum"]),
                     "margin": str(av - ssum), "margin_float": float(av - ssum)})
    nontriv = [r_ for r_ in rows if Fraction(r_["a"]) > 0 or r_["n_positive_exponents"] > 0]
    triv = [r_ for r_ in rows if r_ not in nontriv]
    mn = min(nontriv, key=lambda r_: Fraction(r_["margin"]))
    out["4_A7"] = {
        "L0": "30", "L0_source": "gen_estar_2c.py L0 = 30; recomputed sums with L0 = 30 match the recorded sums",
        "all_sums_match_with_L0_30": all(r_["sum_match"] for r_ in rows),
        "n_monomials": len(rows), "n_trivial_(a=0_and_no_positive_exponent)": len(triv),
        "trivial_indices": [r_["index"] for r_ in triv],
        "min_A7_margin_nontrivial": mn["margin"], "min_A7_margin_nontrivial_float": mn["margin_float"],
        "min_A7_margin_nontrivial_monomial": mn,
        "min_A7_margin_all_(recorded_key_min_A7_margin_2c)": LM["items"]["Estar_46_monomials"]["min_A7_margin_2c"],
        "all_margins_ge_0": all(Fraction(r_["margin"]) >= 0 for r_ in rows),
        "L_star": out_iv(arb(64670000000000).log(), 6),
        "L0_le_L_star": bool(arb(64670000000000).log() >= 30),
        "rows": rows,
    }
    log(f"[4] L0 = 30; min nontrivial margin {mn['margin']} ~ {mn['margin_float']:.6f} (index {mn['index']}, Q {mn['Q']}); "
        f"trivial {len(triv)}: {[r_['index'] for r_ in triv]}")

    # ---------------- [5] bmorEll_eq_ellD1
    progress("[5] bmorEll_eq_ellD1", 5, TOT)
    bl = open(p(SRC["lean_build_log"]), encoding="utf-8", errors="replace").read().splitlines()
    ax = [l for l in bl if "'Goldbach.bmorEll_eq_ellD1' depends on axioms" in l]
    cb = open(p(SRC["lean_Close2cBasic"]), encoding="utf-8").read()
    st = re.search(r"theorem bmorEll_eq_ellD1[^\n]*", cb)
    out["5_bmorEll"] = {
        "statement": st.group(0) if st else None,
        "print_axioms_lines_in_const44_build_log": ax,
        "axioms_standard_only": bool(ax) and all("[propext, Classical.choice, Quot.sound]" in l for l in ax),
        "Close2cBasic_source": lean_src_ok(SRC["lean_Close2cBasic"]),
        "const44_build_completed_lines": [l for l in bl if "Build completed successfully" in l],
        "const44_all_success_criteria": LM.get("all_success_criteria"),
    }
    log(f"[5] {out['5_bmorEll']['statement']}; axiom lines {len(ax)}; std {out['5_bmorEll']['axioms_standard_only']}")

    out["env"] = {"python": sys.version, "python_flint": flint.__version__}
    json.dump(out, open(os.path.join(out_dir, "metrics.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    progress("bitti", TOT, TOT, status="bitti")
    log(f"wrote {a.out} ({time.time() - T0:.1f}s)")


if __name__ == "__main__":
    main()
