"""Constant of the corollary (E(X) for every X >= 4) from the blocks above X_0 = 4*10^18 (ball interval arithmetic).

Setting. The binary Goldbach conjecture is verified for every even n with 4 <= n <= 4*10^18, so every exception lies in
(X_0, X]. For X >= X_0 the blocks N_j = X b^{-j}, 0 <= j <= floor(log(X/X_0)/log b), with last block (X_0, N_{j'}], suffice.
The Chebyshev step is applied with M >= X_0 and with eta(X_0) = Pi^+(X_0)/(2 C_2^- X_0) in place of eta_*, because
Pi^+(x)/x is decreasing on [e^3, oo). The variance bound is needed for N >= X_0 only.

The sharp quantities keep their definitions, including every constant that contains N_* (U_j^#, w_*, kappa_-, and the
constants a_1, a_0, i_0). Only the evaluation point changes from N = N_* to N = X_0. The parameters are those of the theorem
(b, lambda, kappa, N_*, X_0); no parameter is searched.

V1. F(N) := Delta^# sqrt(I^#) + J^# + V^# (with i_0^+ in I^#) is nonincreasing on [N_*, oo) under the monotonicity
    condition for the 46 monomials and 30 affine forms, so F(N) <= F(X_0) for N >= X_0, and
        C_cor^V1 = F(X_0)^2 / [(1 - b^{-1/2}) (C_2^-)^2 (1 - eta(X_0))^2 m_b(lambda)].
V2. i_0 is kept instead of i_0^+:  I'(N) := lambda/4 + i_0/L + eps_I^#/(N L). With
        i_1 := i_0 + eps_I^#(X_0)/X_0,   d := a_0 + sigma^#(X_0)/X_0^{3/4},   u_0 := 1/log X_0,
        h(u) := d lambda/2 + a_1 i_1 + 3 d i_1 u,
    the conditions are: i_1 < 0; lambda/4 + i_1 u_0 > 0; h(0) > 0; h(u_0) > 0; and every monomial
    c N^{-a} prod_j (L + xi_j)^{b_j} of the expansions of eps_I^#/N and sigma^#/N^{3/4} has c >= 0, positive forms at L_*
    and a positive margin a - sum_{b_j > 0} b_j/(L_* + xi_j) (criterion (2) of the monomial lemma with L_0 = L_*).
    Under these conditions g(u) = (a_1 + d u) sqrt(lambda/4 + i_1 u) is increasing on (0, u_0], hence largest at N = X_0, and
        C_cor^V2 = [Delta^#(X_0) sqrt(I'(X_0)) + J^#(X_0) + V^#(X_0)]^2 / [same denominator as in V1].

Before the evaluation at X_0 the program reproduces the recorded values at N = N_*: the upper end of C must equal
1553202849607/500000000000 (so C <= 3.1064056993) and the upper end of the constant without the last term of the formula
must equal 2900668567121/10^12.

The comparison constant is K_ref = (1 + sqrt 2) * C_100 with C_100 = 841387550000000000/183437884010817 exactly, the
constant of the cumulative bound in the repository dancingghost-peng/goldbach-exception-bounds-grh-lean. The program gives a
rigorous lower bound for K_ref / C_cor (rigorous upper end of C_cor) and for K_ref / (C_cor rounded up to two decimals).

All quantities are computed by the unchanged functions of sensitivity_common.py, C_4d.py, C_lean_sensitivity.py and
constants_4d_pre.py (Arb through python-flint, 120 bits), with the auxiliary constants of the full-precision evaluation
(Euler products and c_Lambda cut at 10^8, quadrature with 200000 subintervals). Decimal output: every lower end is rounded
down and every upper end is rounded up.

This constant uses the numerical verification of the binary Goldbach conjecture up to X_0 = 4*10^18 (Oliveira e Silva,
Herzog and Pardi, 2014). It is computed here and is not proved in Lean; the Lean development proves the
theorem and the corollary with the constant 3.11.

Run from the repository root (about 30 s):
  python -B numerics/corollary_X0.py --out out/corollary_X0 --seed 0
Options: --progress FILE, --smoke (coarse settings, no regression, values not meant for use), --low-priority.
Exit code 0 iff the regression at N_* holds (always 0 with --smoke) and the program finishes.
"""
import argparse
import hashlib
import json
import math
import os
import platform
import sys
import time
from datetime import datetime
from fractions import Fraction

HERE = os.path.abspath(__file__)

ap = argparse.ArgumentParser(description="constant of the corollary from the blocks above X_0")
ap.add_argument("--out", required=True, help="run folder (log.txt, metrics.json, command.txt, seeds.txt, env.txt)")
ap.add_argument("--seed", type=int, default=0, help="recorded only; the program is deterministic")
ap.add_argument("--smoke", action="store_true", help="coarse settings (quick test, values not meant for use)")
ap.add_argument("--progress", default=None, help="progress file (default: <out>/progress.txt)")
ap.add_argument("--low-priority", action="store_true", help="run the process at idle (low) CPU priority")
args = ap.parse_args()

LIB = os.path.dirname(HERE)          # numerics/: sensitivity_common.py and the modules it imports
REPO = os.path.dirname(LIB)


def lower_priority():
    if os.name == "nt":
        import ctypes
        IDLE_PRIORITY_CLASS = 0x00000040
        k32 = ctypes.windll.kernel32
        k32.GetCurrentProcess.restype = ctypes.c_void_p
        k32.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        k32.SetPriorityClass.restype = ctypes.c_int
        return bool(k32.SetPriorityClass(k32.GetCurrentProcess(), IDLE_PRIORITY_CLASS))
    os.nice(19)
    return True


PRIORITY = lower_priority() if args.low_priority else None

sys.path.insert(0, LIB)
import sensitivity_common as IC  # noqa: E402
import C_4d as C4  # noqa: E402
import C_lean_sensitivity as CL  # noqa: E402  (same import as in sensitivity.py; it only adds box counters)
import constants_4d_pre as c  # noqa: E402
import flint  # noqa: E402
from flint import arb, fmpq  # noqa: E402

A, PI = IC.A, IC.PI
REG_C = IC.REG_FULL                                   # recorded upper end of C at the theorem parameters
REG_C_10DP = Fraction(31064056993, 10 ** 10)          # C <= 3.1064056993
REG_COR = "2900668567121/1000000000000"               # recorded upper end of the constant without the last term
C100 = Fraction(841387550000000000, 183437884010817)  # exact; K_ref = (1 + sqrt 2) * C100

ROUNDING = ("Every lower end is rounded down and every upper end is rounded up (directed decimal rounding of the exact "
            "endpoints of the Arb enclosures); an enclosure [lo, hi] contains the exact value.")


# ------------------------------------------------------------------ directed decimal output
def fr(point):
    """exact Arb endpoint -> Fraction"""
    r = c.exact_rat(point)
    return Fraction(int(r.p), int(r.q))


def lo_fr(x):
    return fr(x.lower())


def hi_fr(x):
    return fr(x.upper())


def sig(q, digits, up):
    """q rounded to `digits` significant digits, upward (up=True) or downward, as a decimal string"""
    q = Fraction(q)
    if q == 0:
        return "0"
    e = int(math.floor(math.log10(abs(float(q)))))
    while abs(q) >= Fraction(10) ** (e + 1):
        e += 1
    while abs(q) < Fraction(10) ** e:
        e -= 1
    scale = Fraction(10) ** (digits - 1 - e)
    v = q * scale
    n = math.ceil(v) if up else math.floor(v)
    s = str(abs(n))
    ex = e - (digits - 1) + len(s) - 1
    mant = s[0] + ("." + s[1:] if len(s) > 1 else "")
    return f"{'-' if n < 0 else ''}{mant}e{ex:+d}"


def enc(x, digits=16):
    """enclosure [lo rounded down, hi rounded up] with `digits` significant digits"""
    return [sig(lo_fr(x), digits, False), sig(hi_fr(x), digits, True)]


def fixed_up(q, k):
    """q rounded up to k decimals, as an exact decimal string"""
    q = Fraction(q)
    n = math.ceil(q * 10 ** k)
    sgn = "-" if n < 0 else ""
    n = abs(n)
    return f"{sgn}{n // 10 ** k}.{n % 10 ** k:0{k}d}"


def fixed_down(q, k):
    q = Fraction(q)
    n = math.floor(q * 10 ** k)
    sgn = "-" if n < 0 else ""
    n = abs(n)
    return f"{sgn}{n // 10 ** k}.{n % 10 ** k:0{k}d}"


def rat_up(x, k=12):
    return str(c.dec_up(x, k))


def same_ball(x, y):
    return lo_fr(x) == lo_fr(y) and hi_fr(x) == hi_fr(y)


def overlaps(x, y):
    return bool(x.overlaps(y))


# ------------------------------------------------------------------ run record
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


class Record:
    def __init__(self, name, out, progress, seed, smoke):
        self.name = name
        self.out = os.path.abspath(out)
        os.makedirs(self.out, exist_ok=True)
        self.prog = os.path.abspath(progress) if progress else os.path.join(self.out, "progress.txt")
        self.smoke = smoke
        self.t0 = time.time()
        self.start = datetime.now()
        self.logf = open(os.path.join(self.out, "log.txt"), "w", encoding="utf-8")
        with open(os.path.join(self.out, "command.txt"), "w", encoding="utf-8") as f:
            f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
        with open(os.path.join(self.out, "seeds.txt"), "w", encoding="utf-8") as f:
            f.write(f"seed={seed} (recorded only; the program is deterministic and uses no random numbers)\n")
        mods = [("this program", HERE)]
        for m in (IC, C4, CL, c, sys.modules.get("C_4d_A6sharp")):
            if m is not None:
                mods.append((m.__name__, os.path.abspath(m.__file__)))
        s1 = os.path.join(LIB, "S1_rigorous.py")  # make_lemma_iplus in sensitivity_common.py repeats its computation of a_0
        if os.path.isfile(s1):
            mods.append(("S1_rigorous (its computation of a_0 is repeated in sensitivity_common.py; not imported)", s1))
        try:
            import psutil
            ram = f"{psutil.virtual_memory().total / 2 ** 30:.1f} GiB"
        except Exception:  # pragma: no cover
            ram = "unknown"
        with open(os.path.join(self.out, "env.txt"), "w", encoding="utf-8") as f:
            f.write(f"python {sys.version}\nplatform {platform.platform()}\n"
                    f"processor {platform.processor()}\nlogical cpus {os.cpu_count()}\nram {ram}\n"
                    f"python-flint {flint.__version__}\nFLINT {getattr(flint, '__FLINT_VERSION__', 'unknown')}\n"
                    f"arb precision (bits) {flint.ctx.prec}\nflint threads {flint.ctx.threads}\n"
                    f"low priority requested {args.low_priority} (set: {PRIORITY})\n")
            for label, p in mods:
                f.write(f"sha256 {os.path.relpath(p, REPO).replace(os.sep, '/')} {sha(p)}  [{label}]\n")

    def log(self, m):
        s = f"[{time.time() - self.t0:8.2f}s] {m}"
        print(s, flush=True)
        self.logf.write(s + "\n")
        self.logf.flush()

    def progress(self, stage, done, total, status="running"):
        now = datetime.now()
        frac = done / total if total else 1.0
        eta = "-"
        if 0 < frac < 1:
            eta = datetime.fromtimestamp(self.start.timestamp() + (now - self.start).total_seconds() / frac).strftime(
                "%Y-%m-%d %H:%M:%S")
        os.makedirs(os.path.dirname(self.prog), exist_ok=True)
        with open(self.prog, "w", encoding="utf-8") as f:
            f.write(f"run: {self.name}{' (smoke)' if self.smoke else ''}\nrun folder: {self.out}\nstage: {stage}\n"
                    f"done/total: {done}/{total} ({100 * frac:.1f}%)\nstart: {self.start:%Y-%m-%d %H:%M:%S}\n"
                    f"last update: {now:%Y-%m-%d %H:%M:%S}\nESTIMATED end (from the observed speed): {eta}\n"
                    f"status: {status}\n")

    def dump(self, M):
        with open(os.path.join(self.out, "metrics.json"), "w", encoding="utf-8") as f:
            json.dump(M, f, indent=1, ensure_ascii=False, default=str)


# ------------------------------------------------------------------ monomials of eps_I^#/N and sigma^#/N^{3/4}
def paper_form_name(name):
    """B1..B11 are the base forms f_1..f_11, M1..M19 the merged forms f_12..f_30"""
    k = int(name[1:])
    return f"f_{k}" if name[0] == "B" else f"f_{11 + k}"


def part_times_L(Q, fm):
    """the monomials of Q with a > 0, multiplied by L (form B1 = L)"""
    return C4.Poly({k: v for k, v in Q.t.items() if k[0] < 0}) * C4.Poly.F(fm.by["B1"], 1)


def margins(P, fm, LS, label):
    rows = []
    for ((_, fs), _), m in zip(P.t.items(), C4.monomials(P, fm)):   # C4.monomials iterates P.t in the same order
        a = A(m["a"])
        s = arb(0)
        forms_pos = True
        factors = []
        for fid, bq in fs:
            name = paper_form_name(fm.reg[fid][0])
            factors.append(name if bq == 1 else f"{name}^{bq}")
        for b, xi, fid in m["bc"]:
            if not (LS + xi) > 0:
                forms_pos = False
            if b > 0:
                s += b / (LS + xi)
        mar = a - s
        coef_ok = bool(m["gamma"].lower() >= 0)
        ok = bool(mar > 0) and coef_ok and forms_pos
        crit2 = C4.a7_check(a, [(b, xi) for b, xi, _ in m["bc"]], LS)
        crit1 = C4.a7p_check(a, [(b, xi) for b, xi, _ in m["bc"]], LS)[0]
        rows.append({"quantity": label, "a": str(m["a"]), "factors": " ".join(factors) if factors else "1",
                     "factors_program": [[fm.reg[fid][0], str(bq)] for fid, bq in fs],
                     "c": enc(m["gamma"], 8), "c_nonnegative": coef_ok, "forms_positive_at_L_star": forms_pos,
                     "margin": enc(mar, 10), "margin_lower_6sig_down": sig(lo_fr(mar), 6, False),
                     "margin_positive": bool(mar > 0), "ok": ok,
                     "criterion2_program": bool(crit2), "criterion1_program": bool(crit1)})
    rows.sort(key=lambda r: (Fraction(r["a"]), r["factors"]))
    return rows


# ------------------------------------------------------------------ main
def main():
    R = Record("corollary_X0", args.out, args.progress, args.seed, args.smoke)
    log = R.log
    cfg = IC.COARSE if args.smoke else IC.FULL
    total = 7
    log("constant of the corollary from the blocks above X_0 (V1 and V2); ball interval arithmetic (Arb, "
        f"{flint.ctx.prec} bits)")
    log("ROUNDING: " + ROUNDING)
    log(f"smoke={args.smoke}; settings {cfg}; t1 = {IC.T1}")
    b_fr, lam_fr, kap_fr, Ns_fr = IC.PAR
    X0_fr = IC.X0_TAB
    M = {"label": "constant of the corollary (all X >= 4) from the blocks above X_0; V1 and V2",
         "rounding": ROUNDING, "smoke": args.smoke, "settings": cfg, "t1": str(IC.T1),
         "parameters": {"b": str(b_fr), "lambda": str(lam_fr), "kappa": str(kap_fr), "N_star": str(Ns_fr),
                        "X0": str(X0_fr)}}

    # ---- 1. auxiliary constants (full-precision evaluation)
    R.progress("auxiliary constants", 0, total)
    CL.PROG = None
    K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
    n0r = CL.n0_tol(cfg["tol0"], log)
    n0 = n0r["n0"]
    C5 = bool(n0r["r"]["n0D1"].upper() <= arb(n0r["r"]["n0D1_rat"]) and n0r["r"]["n0z"].upper() <= arb(n0r["r"]["n0z_rat"]))
    M["auxiliary_constants"] = {
        "cut_P": cfg["P"], "cut_M_cLambda": cfg["M"], "quadrature_subintervals": cfg["n"],
        "c1(c_8b)": enc(K["c_8b"]), "c2(c_half)": enc(K["c_half"]), "c3(c_T)": enc(K["c_T"]), "c4(c_g)": enc(K["c_g"]),
        "c_Theta": enc(K["cTheta"]), "c_e": enc(K["ce"]), "c_Lambda": enc(K["cLambda"]), "c_L": enc(K["cL11"]),
        "Phi_zeta_plus(0)(z0)": enc(K["z0"]), "Upsilon_1_plus(0)(J10)": enc(K["J10"]),
        "n_L(n0_D1)": n0r["r"]["n0D1_rat"], "n_zeta(n0_z)": n0r["r"]["n0z_rat"], "C2_minus_rational_lower": info["C2m_rational"],
        "C5_n0_valid": C5}
    R.dump(M)

    # ---- 2. check at N = N_*: recorded C and recorded constant without the last term
    R.progress("check at N_*", 1, total)
    ev = IC.C_at_x0(IC.PAR, X0_fr, K, n0, cfg["tolU"])
    cond = dict(ev["cond"])
    cond["C5"] = C5
    C_rat = rat_up(ev["C"], 12)
    Ccor_rat = rat_up(ev["C_cor"], 12)
    C_10 = Fraction(str(c.dec_up(ev["C"], 10)))
    chk = {"C_interval": enc(ev["C"]), "C_upper_rational_12dp": C_rat, "C_upper_10dp": fixed_up(hi_fr(ev["C"]), 10),
           "C_upper_equals_record": C_rat == REG_C, "C_le_3.1064056993": C_10 <= REG_C_10DP,
           "C_cor_interval": enc(ev["C_cor"]), "C_cor_upper_rational_12dp": Ccor_rat,
           "C_cor_upper_12dp": IC.updec(ev["C_cor"], 12), "C_cor_upper_equals_record": Ccor_rat == REG_COR,
           "conditions_C1_C7": cond, "estar": ev["estar"], "i0": enc(ev["i0"]), "a1": enc(ev["a1"]), "a0": enc(ev["a0"]),
           "Delta_sharp(N_*)": enc(ev["s"]), "I_sharp(N_*)": enc(ev["i"]), "J_sharp(N_*)": enc(ev["j"]),
           "V_sharp(N_*)": enc(ev["b"]), "K_star": enc(ev["K"]), "eta_star": enc(ev["eta"]), "m_b": enc(ev["m_b"]),
           "m_b_branch": ev["m_b_branch"], "kappa_minus": enc(ev["kapm"])}
    reg_ok = (chk["C_upper_equals_record"] and chk["C_le_3.1064056993"] and chk["C_cor_upper_equals_record"]
              and all(cond.values()))
    chk["all_hold"] = reg_ok
    M["check_at_N_star"] = chk
    log(f"[N_*] C in {chk['C_interval']} -> upper {C_rat} (record {REG_C}: {chk['C_upper_equals_record']}); "
        f"C <= 3.1064056993: {chk['C_le_3.1064056993']}")
    log(f"[N_*] constant without the last term in {chk['C_cor_interval']} -> upper {Ccor_rat} = {chk['C_cor_upper_12dp']} "
        f"(record {REG_COR}: {chk['C_cor_upper_equals_record']}); conditions {cond}")
    R.dump(M)

    # ---- 3. sharp quantities at N = X_0 (constants with N_* unchanged)
    R.progress("sharp quantities at X_0", 2, total)
    lam, kap, Ns, b, X0 = A(lam_fr), A(kap_fr), A(Ns_fr), A(b_fr), A(X0_fr)
    kapm = kap - 1 / Ns.sqrt()
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": ev["a1"], "a0": ev["a0"],
           "w": 1 / (lam * Ns.sqrt()) + PI / kapm}   # the same dictionary as in sensitivity_common.C_at_x0
    shN = C4.sharp(par, K, Ns)
    m, mbr = C4.mb(b, lam)
    eta_s = C4.eta_star(Ns, K["C2m"])
    pref_s = C4.F1(b) * K["F2"] / ((1 - eta_s) ** 2) / m
    same_N = {"K_star": same_ball(shN["K"], ev["K"]), "C_cor": same_ball(pref_s * shN["K"], ev["C_cor"])}
    shX = C4.sharp(par, K, X0)
    D, I, J, V = shX["s"], shX["i"], shX["j"], shX["b"]
    F = D * I.sqrt() + J + V
    etaX = C4.eta_star(X0, K["C2m"])
    F1 = C4.F1(b)
    pref = F1 * K["F2"] / ((1 - etaX) ** 2) / m
    Ccor1 = pref * shX["K"]
    L0 = X0.log()
    LS = Ns.log()
    log(f"[X_0] recomputation at N_* identical to the chain: {same_N}")

    # ---- 4. V1
    R.progress("V1", 3, total)
    v1 = {"Delta_sharp(X0)": enc(D), "I_sharp(X0)": enc(I), "J_sharp(X0)": enc(J), "V_sharp(X0)": enc(V),
          "F(X0)": enc(F), "F(X0)^2": enc(shX["K"]), "F(X0)^2_equals_F_squared": overlaps(shX["K"], F * F),
          "F(N_star)": enc(shN["s"] * shN["i"].sqrt() + shN["j"] + shN["b"]),
          "F(X0)_le_F(N_star)": bool(F.upper() <= (shN["s"] * shN["i"].sqrt() + shN["j"] + shN["b"]).lower()),
          "eta(X0)": enc(etaX), "eta(X0)_lt_1": bool(etaX < 1), "eta_star": enc(eta_s),
          "one_over_(1-b^-1/2)": enc(F1), "one_over_C2minus_squared": enc(K["F2"]), "m_b": enc(m), "m_b_branch": mbr,
          "one_over_(1-eta(X0))^2": enc(1 / (1 - etaX) ** 2), "prefactor": enc(pref),
          "monotonicity_condition_at_N_star(C6)": cond.get("C6"),
          "C_cor_V1": enc(Ccor1), "C_cor_V1_upper_rational_12dp": rat_up(Ccor1, 12),
          "C_cor_V1_upper_12dp": fixed_up(hi_fr(Ccor1), 12), "C_cor_V1_printed_2dp_up": fixed_up(hi_fr(Ccor1), 2)}
    v1["conditions_hold"] = bool(v1["eta(X0)_lt_1"] and v1["monotonicity_condition_at_N_star(C6)"] and all(cond.values()))
    M["V1"] = v1
    log(f"[V1] Delta#(X0) {v1['Delta_sharp(X0)']}; I#(X0) {v1['I_sharp(X0)']}; J#(X0) {v1['J_sharp(X0)']}; "
        f"V#(X0) {v1['V_sharp(X0)']}")
    log(f"[V1] F(X0) {v1['F(X0)']} (F(N_*) {v1['F(N_star)']}); eta(X0) {v1['eta(X0)']} (eta_* {v1['eta_star']})")
    log(f"[V1] C_cor^V1 in {v1['C_cor_V1']} -> upper {v1['C_cor_V1_upper_12dp']}; rounded up to two decimals "
        f"{v1['C_cor_V1_printed_2dp_up']}; conditions hold: {v1['conditions_hold']}")
    R.dump(M)

    # ---- 5. V2
    R.progress("V2", 4, total)
    a1, a0 = par["a1"], par["a0"]
    i0 = shX["i0"]
    eI = shX["eps_I"]
    sg = shX["sigma_S"]
    N34 = X0.root(4) ** 3                      # as in C_4d.sharp
    epsN = eI / X0
    sigN = sg / N34
    i1 = i0 + epsN
    d = a0 + sigN
    u0 = 1 / L0
    h0 = d * lam / 2 + a1 * i1
    hu0 = d * lam / 2 + a1 * i1 + 3 * d * i1 * u0
    Iaff = lam / 4 + i1 * u0
    Ipr = lam / 4 + i0 / L0 + eI / (X0 * L0)
    G = D * Ipr.sqrt() + J + V
    Ccor2 = pref * G ** 2
    Ccor2_alt = pref * ((a1 + d * u0) * Iaff.sqrt() + J + V) ** 2
    v2c = {"i1_lt_0": bool(i1 < 0), "lambda/4+i1*u0_gt_0": bool(Iaff > 0), "h(0)_gt_0": bool(h0 > 0),
           "h(u0)_gt_0": bool(hu0 > 0)}
    # monomials
    fm, Qs = ev["fm"], ev["Qs"]
    P_eps = part_times_L(Qs["i"], fm)
    P_sig = part_times_L(Qs["s"], fm)
    mon = margins(P_eps, fm, LS, "eps_I^#/N") + margins(P_sig, fm, LS, "sigma^#/N^{3/4}")
    mon_ok = all(r["ok"] for r in mon)
    v2c["monomial_margins_positive(L0=L_star)"] = mon_ok
    expansion_checks = {
        "eps_I/N_at_X0": overlaps(P_eps.eval(fm, X0), epsN), "sigma/N^{3/4}_at_X0": overlaps(P_sig.eval(fm, X0), sigN),
        "eps_I/N_at_N_star": overlaps(P_eps.eval(fm, Ns), shN["eps_I"] / Ns),
        "sigma/N^{3/4}_at_N_star": overlaps(P_sig.eval(fm, Ns), shN["sigma_S"] / Ns.root(4) ** 3),
        "I_sharp_at_X0": overlaps(Qs["i"].eval(fm, X0), I), "Delta_sharp_at_X0": overlaps(Qs["s"].eval(fm, X0), D),
        "Delta_sharp(X0)=a1+d*u0": overlaps(D, a1 + d * u0), "I'(X0)=lambda/4+i1*u0": overlaps(Ipr, Iaff),
        "C_cor_V2_two_forms_overlap": overlaps(Ccor2, Ccor2_alt)}
    min_margin = min((Fraction(r["margin_lower_6sig_down"]) for r in mon), default=None)
    v2 = {"i0": enc(i0), "a1": enc(a1), "a0": enc(a0), "eps_I_sharp(X0)/X0": enc(epsN), "i1": enc(i1),
          "sigma_sharp(X0)/X0^{3/4}": enc(sigN), "d": enc(d), "u0=1/log(X0)": enc(u0), "log(X0)": enc(L0),
          "h(0)": enc(h0), "h(u0)": enc(hu0), "lambda/4+i1*u0": enc(Iaff), "I_prime(X0)": enc(Ipr),
          "Delta_sharp(X0)": enc(D), "J_sharp(X0)": enc(J), "V_sharp(X0)": enc(V),
          "Delta_sharp(X0)*sqrt(I_prime(X0))+J+V": enc(G), "prefactor": enc(pref), "eta(X0)": enc(etaX),
          "C_cor_V2": enc(Ccor2), "C_cor_V2_upper_rational_12dp": rat_up(Ccor2, 12),
          "C_cor_V2_upper_12dp": fixed_up(hi_fr(Ccor2), 12), "C_cor_V2_printed_2dp_up": fixed_up(hi_fr(Ccor2), 2),
          "C_cor_V2_alternative_form_(a1+d*u0)sqrt(lambda/4+i1*u0)": enc(Ccor2_alt),
          "auxiliary_facts": {"a1_gt_0": bool(a1 > 0), "d_gt_0": bool(d > 0), "L_star": enc(LS)},
          "conditions": v2c, "conditions_hold": all(v2c.values()) and all(cond.values()) and bool(etaX < 1),
          "monomials": {"count": len(mon), "count_eps_I_over_N": sum(r["quantity"] == "eps_I^#/N" for r in mon),
                        "count_sigma_over_N34": sum(r["quantity"] != "eps_I^#/N" for r in mon),
                        "smallest_margin_lower_6sig_down": None if min_margin is None else sig(min_margin, 6, False),
                        "rows": mon},
          "expansion_checks": expansion_checks, "expansion_checks_hold": all(expansion_checks.values())}
    M["V2"] = v2
    log(f"[V2] i0 {v2['i0']}; eps_I#(X0)/X0 {v2['eps_I_sharp(X0)/X0']}; i1 {v2['i1']}")
    log(f"[V2] sigma#(X0)/X0^(3/4) {v2['sigma_sharp(X0)/X0^{3/4}']}; d {v2['d']}; u0 {v2['u0=1/log(X0)']}")
    log(f"[V2] h(0) {v2['h(0)']}; h(u0) {v2['h(u0)']}; lambda/4+i1 u0 {v2['lambda/4+i1*u0']}; I'(X0) {v2['I_prime(X0)']}")
    for r in mon:
        log(f"[V2] monomial {r['quantity']}: a={r['a']} factors {r['factors']} c in {r['c']} margin in {r['margin']} "
            f"ok={r['ok']}")
    log(f"[V2] conditions {v2c}; expansion checks {expansion_checks}")
    log(f"[V2] C_cor^V2 in {v2['C_cor_V2']} -> upper {v2['C_cor_V2_upper_12dp']}; rounded up to two decimals "
        f"{v2['C_cor_V2_printed_2dp_up']}; conditions hold: {v2['conditions_hold']}")
    R.dump(M)

    # ---- 6. ratio to the comparison constant
    R.progress("ratios", 5, total)
    Kref = (1 + arb(2).sqrt()) * arb(fmpq(C100.numerator, C100.denominator))
    rat = {"K_ref_definition": "(1+sqrt 2)*841387550000000000/183437884010817", "K_ref": enc(Kref)}
    for tag, Cc, pr in (("V1", Ccor1, v1["C_cor_V1_printed_2dp_up"]), ("V2", Ccor2, v2["C_cor_V2_printed_2dp_up"])):
        r1 = Kref / arb(fmpq(int(hi_fr(Cc).numerator), int(hi_fr(Cc).denominator)))   # K_ref / (upper end of C_cor)
        pq = Fraction(pr)
        r2 = Kref / arb(fmpq(pq.numerator, pq.denominator))                          # K_ref / (printed constant)
        rat[tag] = {"K_ref_over_C_cor_upper": enc(r1), "lower_bound": sig(lo_fr(r1), 10, False),
                    "lower_bound_2sig_down": sig(lo_fr(r1), 2, False),
                    "printed_constant": pr, "K_ref_over_printed": enc(r2),
                    "lower_bound_printed": sig(lo_fr(r2), 10, False),
                    "lower_bound_printed_2sig_down": sig(lo_fr(r2), 2, False)}
        log(f"[ratio {tag}] K_ref/C_cor >= {rat[tag]['lower_bound']} (two significant digits, down: "
            f"{rat[tag]['lower_bound_2sig_down']}); K_ref/{pr} >= {rat[tag]['lower_bound_printed']} "
            f"(down: {rat[tag]['lower_bound_printed_2sig_down']})")
    M["ratio"] = rat

    # ---- 7. summary
    ok = reg_ok and all(same_N.values()) and v2["expansion_checks_hold"] if not args.smoke else True
    M["recomputation_at_N_star_identical"] = same_N
    M["summary"] = {"C_cor_V1_upper_12dp": v1["C_cor_V1_upper_12dp"], "C_cor_V1_printed": v1["C_cor_V1_printed_2dp_up"],
                    "V1_conditions_hold": v1["conditions_hold"],
                    "C_cor_V2_upper_12dp": v2["C_cor_V2_upper_12dp"], "C_cor_V2_printed": v2["C_cor_V2_printed_2dp_up"],
                    "V2_conditions_hold": v2["conditions_hold"],
                    "ratio_V1_lower_2sig": rat["V1"]["lower_bound_2sig_down"],
                    "ratio_V2_lower_2sig": rat["V2"]["lower_bound_2sig_down"],
                    "check_at_N_star_holds": reg_ok if not args.smoke else "smoke (coarse settings; no regression)"}
    M["seconds"] = round(time.time() - R.t0, 1)
    M["status"] = "finished" if ok else "failed: check at N_* or consistency check does not hold"
    R.dump(M)
    R.progress("finished", total, total, status=M["status"])
    log(f"finished; status {M['status']}; summary {M['summary']}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
