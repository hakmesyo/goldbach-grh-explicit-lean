"""H_e_enclosure: rigorous enclosure of H(e) = 2 + 2/e - e (Lemma K, code/notes/lemmas_4c_part4.md section 3, step 4; claims #146).

Three independent enclosures:
  (A) python-flint arb (ball arithmetic), --prec bits;
  (B) mpmath interval arithmetic (mpmath.iv), --dps digits;
  (C) exact rationals: e in [S_N, S_N + 1/(N! N)], S_N = sum_{k=0}^{N} 1/k!, and H is decreasing in e on (0, inf)
      (dH/de = -2/e^2 - 1 < 0), so H in [H(S_N + 1/(N! N)), H(S_N)] exactly.
Pre-registered criteria (prereg.md in the run folder, written before the run; its sha256 is recorded):
  (1) lower end of every enclosure > 0;
  (2) 4 significant digits fixed: lower and upper end of every enclosure round (half-even, decimal) to the same 4-significant-digit
      value, and the three enclosures agree on it.
Also reads (does not compile) the Lean file code/lean/Goldbach/Analytic/LemmaEK.lean and reports the line of the theorem
two_add_two_div_e_sub_e_pos, the file sha256, and the matching '#print axioms' line of results/faz5_const44/20261127-164331.

Usage (project root):
  <data>/venv/Scripts/python.exe -B code/numerics/H_e_enclosure.py --out results/H_e_enclosure/<ts> --seed 0
Deterministic; the seed is recorded only.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import sys
from decimal import Decimal, ROUND_HALF_EVEN, ROUND_FLOOR, ROUND_CEILING, getcontext
from fractions import Fraction
from math import factorial

import flint
import mpmath

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_FILE = os.path.join(ROOT, "code", "lean", "Goldbach", "Analytic", "LemmaEK.lean")
LEAN_NAME = "two_add_two_div_e_sub_e_pos"
LEAN_NS = "Goldbach.Analytic.LemmaEK"
AXIOMS_FILE = os.path.join(ROOT, "results", "faz5_const44", "20261127-164331", "print_axioms.txt")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def frac_to_dec(q, digits, rounding):
    getcontext().prec = digits + 20
    d = Decimal(q.numerator) / Decimal(q.denominator)
    exp = Decimal(1).scaleb(-digits)
    return d.quantize(exp, rounding=rounding)


def sig4(q):
    """Round the exact rational q > 0 to 4 significant digits (half-even), returned as a string."""
    getcontext().prec = 80
    d = Decimal(q.numerator) / Decimal(q.denominator)
    e = d.adjusted()
    return str(d.quantize(Decimal(1).scaleb(e - 3), rounding=ROUND_HALF_EVEN))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--prec", type=int, default=256)
    ap.add_argument("--dps", type=int, default=60)
    ap.add_argument("--nterms", type=int, default=40)
    ap.add_argument("--prereg", default=None)
    a = ap.parse_args()
    out = a.out if os.path.isabs(a.out) else os.path.join(ROOT, a.out)
    os.makedirs(out, exist_ok=True)
    m = {"seed": a.seed, "deterministic": True, "quantity": "H(e) = 2 + 2/e - e"}

    if a.prereg:
        pp = a.prereg if os.path.isabs(a.prereg) else os.path.join(ROOT, a.prereg)
        m["prereg"] = {"path": os.path.relpath(pp, ROOT).replace("\\", "/"), "sha256": sha256(pp),
                       "mtime": os.path.getmtime(pp)}

    # (A) arb
    flint.ctx.prec = a.prec
    e_arb = flint.arb(1).exp()
    H_arb = 2 + 2 / e_arb - e_arb
    lo_a, hi_a = H_arb.lower(), H_arb.upper()   # arb endpoints (exact dyadics)
    # exact rationals for endpoints via man_exp
    def arb_to_frac(x):
        man, ex = x.man_exp()
        man, ex = int(man), int(ex)
        return Fraction(man) * (Fraction(2) ** ex)
    lo_aq, hi_aq = arb_to_frac(lo_a), arb_to_frac(hi_a)
    m["arb"] = {"prec_bits": a.prec, "ball": H_arb.str(50, radius=True),
                "lower_dec40_floor": str(frac_to_dec(lo_aq, 40, ROUND_FLOOR)),
                "upper_dec40_ceil": str(frac_to_dec(hi_aq, 40, ROUND_CEILING)),
                "rad": float(H_arb.rad()), "lower_gt_0": lo_aq > 0,
                "sig4_lower": sig4(lo_aq), "sig4_upper": sig4(hi_aq)}

    # (B) mpmath interval
    mpmath.iv.dps = a.dps
    e_iv = mpmath.iv.e
    H_iv = mpmath.iv.mpf(2) + mpmath.iv.mpf(2) / e_iv - e_iv
    # endpoints read exactly from the raw mpf tuples (sign, man, exp, bc); converting through mpmath.mpf would round
    # to the mp context precision (53 bits), which the smoke run 20261130-131114 showed.
    def mpf_tuple_to_frac(t):
        sign, man, ex, _bc = t
        q = Fraction(int(man)) * (Fraction(2) ** int(ex))
        return -q if sign else q
    a_t, b_t = H_iv._mpi_
    lo_bq, hi_bq = mpf_tuple_to_frac(a_t), mpf_tuple_to_frac(b_t)
    m["mpmath_iv"] = {"dps": a.dps, "lower_dec40_floor": str(frac_to_dec(lo_bq, 40, ROUND_FLOOR)),
                      "upper_dec40_ceil": str(frac_to_dec(hi_bq, 40, ROUND_CEILING)),
                      "width": float(hi_bq - lo_bq), "lower_gt_0": lo_bq > 0,
                      "sig4_lower": sig4(lo_bq), "sig4_upper": sig4(hi_bq)}

    # (C) exact rationals
    N = a.nterms
    S = sum(Fraction(1, factorial(k)) for k in range(N + 1))
    e_lo, e_hi = S, S + Fraction(1, factorial(N) * N)
    H = lambda x: 2 + 2 / x - x
    lo_cq, hi_cq = H(e_hi), H(e_lo)
    m["exact_rational"] = {"nterms": N, "e_lower_dec40": str(frac_to_dec(e_lo, 40, ROUND_FLOOR)),
                           "e_upper_dec40": str(frac_to_dec(e_hi, 40, ROUND_CEILING)),
                           "lower_dec40_floor": str(frac_to_dec(lo_cq, 40, ROUND_FLOOR)),
                           "upper_dec40_ceil": str(frac_to_dec(hi_cq, 40, ROUND_CEILING)),
                           "width": float(hi_cq - lo_cq), "lower_gt_0": lo_cq > 0,
                           "sig4_lower": sig4(lo_cq), "sig4_upper": sig4(hi_cq)}
    # simple short certificate (as in the Lean proof): e < 2.7182818286 gives H(e) > H(2.7182818286)
    short = H(Fraction(27182818286, 10 ** 10))
    m["short_certificate"] = {"e_upper": "2.7182818286 (Mathlib Real.exp_one_lt_d9)",
                              "H_at_e_upper_dec12_floor": str(frac_to_dec(short, 12, ROUND_FLOOR)),
                              "positive": short > 0}

    # intersection (all three are valid enclosures)
    lo, hi = max(lo_aq, lo_bq, lo_cq), min(hi_aq, hi_bq, hi_cq)
    m["intersection"] = {"lower_dec30_floor": str(frac_to_dec(lo, 30, ROUND_FLOOR)),
                         "upper_dec30_ceil": str(frac_to_dec(hi, 30, ROUND_CEILING)),
                         "nonempty": lo <= hi}
    m["value_dec20"] = str(frac_to_dec(lo, 20, ROUND_FLOOR)) + " .. " + str(frac_to_dec(hi, 20, ROUND_CEILING))
    m["value_sig4"] = sig4(lo)
    m["value_sig3_check"] = Fraction(1745, 100000) <= lo and hi < Fraction(1755, 100000)
    m["value_sig3"] = "0.0175" if m["value_sig3_check"] else None
    m["value_sig3_note"] = "3 significant digits taken directly from the exact interval: it lies in [0.01745, 0.01755)"

    sigs = {k: (m[k]["sig4_lower"], m[k]["sig4_upper"]) for k in ("arb", "mpmath_iv", "exact_rational")}
    c1 = all(m[k]["lower_gt_0"] for k in sigs)
    c2 = all(s[0] == s[1] for s in sigs.values()) and len({s[0] for s in sigs.values()}) == 1
    m["criteria"] = {"c1_lower_gt_0_all": c1, "c2_sig4_fixed_and_agree": c2}
    m["all_success_criteria"] = c1 and c2 and m["intersection"]["nonempty"]

    # Lean (read only)
    with open(LEAN_FILE, encoding="utf-8") as f:
        lines = f.read().splitlines()
    ln = [i + 1 for i, s in enumerate(lines) if re.match(r"\s*theorem\s+" + LEAN_NAME + r"\b(?!_)", s)]
    uses = [i + 1 for i, s in enumerate(lines) if re.search(r"\b" + LEAN_NAME + r"\b(?!_)", s) and (i + 1) not in ln]
    ax = None
    if os.path.exists(AXIOMS_FILE):
        with open(AXIOMS_FILE, encoding="utf-8") as f:
            for s in f:
                if ("'" + LEAN_NS + "." + LEAN_NAME + "'") in s:
                    ax = s.strip()
    m["lean"] = {"name": LEAN_NS + "." + LEAN_NAME, "file": os.path.relpath(LEAN_FILE, ROOT).replace("\\", "/"),
                 "line": ln, "statement": lines[ln[0] - 1].strip() if ln else None, "used_at_lines": uses,
                 "file_sha256": sha256(LEAN_FILE), "compiled_here": False,
                 "print_axioms_source": os.path.relpath(AXIOMS_FILE, ROOT).replace("\\", "/"), "print_axioms_line": ax}

    with open(os.path.join(out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(m, f, indent=2, ensure_ascii=False)
    with open(os.path.join(out, "env.txt"), "w", encoding="utf-8") as f:
        f.write("python " + sys.version + "\n")
        f.write("platform " + platform.platform() + "\n")
        f.write("processor " + platform.processor() + "\n")
        f.write("python-flint " + flint.__version__ + "\n")
        f.write("mpmath " + mpmath.__version__ + "\n")
        f.write("sha256 code/numerics/H_e_enclosure.py " + sha256(os.path.abspath(__file__)) + "\n")
        f.write("sha256 " + m["lean"]["file"] + " " + m["lean"]["file_sha256"] + " (read only)\n")
    with open(os.path.join(out, "seeds.txt"), "w", encoding="utf-8") as f:
        f.write("seed %d (deterministic computation; seed recorded only)\n" % a.seed)
    print(json.dumps(m, indent=2, ensure_ascii=False))
    print("ALL_SUCCESS_CRITERIA", m["all_success_criteria"])


if __name__ == "__main__":
    main()
