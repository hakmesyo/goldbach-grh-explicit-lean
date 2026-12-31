"""Shared parts of sensitivity.py: run record, the bound a_0, and the evaluation chain for C with X_0 as a parameter.

make_lemma_iplus repeats the computing statements of the function of the same name in S1_rigorous.py (that program parses
its command line at module level and cannot be imported). It is not a verbatim copy: the comments are shortened, the
optional detailed output (argument detail=True) is left out, and the returned dictionary has four more entries (phi0x,
phi0d, cA, cB). The computation of a_1 and a_0 is the same, and every full run checks it by a regression: at the parameters
of the theorem the upper end of C must equal the value recorded in logs/S1_rigorous/20261130-165231
(1553202849607/500000000000).

C_at_x0 is the same chain as C_4d_A6sharp.C_at; X_0 is a parameter, and the value without the last term of the formula
(C_cor) and the leading part (C_lead) are returned as well.

The record is in logs/sensitivity; logs/sensitivity/NOTE.md compares it with an earlier run of the same computing functions.
"""
import hashlib
import json
import os
import platform
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

HERE = os.path.abspath(__file__)
NUM = os.path.dirname(HERE)
sys.path.insert(0, NUM)
import C_4d_A6sharp as CA6  # noqa: E402
import C_4d as C4  # noqa: E402
import constants_4d_pre as c  # noqa: E402
import flint  # noqa: E402
from flint import arb, fmpq  # noqa: E402

PI, E, ONE, ZERO = C4.PI, C4.E, C4.ONE, C4.ZERO
SQPI, S2P, SP2, N1 = C4.SQPI, C4.S2P, C4.SP2, C4.N1
iv2, flu, A = C4.iv2, C4.flu, C4.A

PAR = (Fr(207, 50), Fr(667, 1250), Fr(3773, 10000), Fr(64670000000000))  # b, lambda, kappa, N_* (theorem parameters)
X0_TAB = Fr(4 * 10 ** 18)
T1 = fmpq(1, 100000)
REG_FULL = "1553202849607/500000000000"   # S1_rigorous/20261130-165231 scenarios.full.iplus.C_rational_upper
REG_COARSE = None
FULL = dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12)
COARSE = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


class Run:
    """Run folder: log, progress file, command, seed and environment record."""

    def __init__(self, name, out, progress, seed, smoke, files):
        self.name = name
        self.out = os.path.abspath(out)
        os.makedirs(self.out, exist_ok=True)
        self.prog = progress or os.path.join(self.out, "progress.txt")
        self.smoke = smoke
        self.t0 = time.time()
        self.start = datetime.now()
        self.logf = open(os.path.join(self.out, "log.txt"), "w", encoding="utf-8")
        with open(os.path.join(self.out, "command.txt"), "w", encoding="utf-8") as f:
            f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
        with open(os.path.join(self.out, "seeds.txt"), "w", encoding="utf-8") as f:
            f.write(f"seed={seed} (recorded only; the program is deterministic)\n")
        allf = [HERE] + [os.path.join(NUM, x) for x in ("C_4d_A6sharp.py", "C_4d.py", "C_lean_sensitivity.py",
                                                        "constants_4d_pre.py", "S1_rigorous.py")] + list(files)
        with open(os.path.join(self.out, "env.txt"), "w", encoding="utf-8") as f:
            f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
                    f"python-flint {flint.__version__}\narb precision (bits) {flint.ctx.prec}\n")
            for p in allf:
                f.write(f"sha256 numerics/{os.path.relpath(p, NUM).replace(os.sep, '/')} {sha(p)}\n")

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
        os.makedirs(os.path.dirname(os.path.abspath(self.prog)), exist_ok=True)
        with open(self.prog, "w", encoding="utf-8") as f:
            f.write(f"run: {self.name}{' (smoke)' if self.smoke else ''}\nstage: {stage}\n"
                    f"done/total: {done}/{total} ({100 * frac:.1f}%)\nstart: {self.start:%Y-%m-%d %H:%M:%S}\n"
                    f"last update: {now:%Y-%m-%d %H:%M:%S}\nestimated end (from the observed speed): {eta}\n"
                    f"status: {status}\n")

    def dump(self, M):
        with open(os.path.join(self.out, "metrics.json"), "w", encoding="utf-8") as f:
            json.dump(M, f, indent=1, ensure_ascii=False, default=str)


# ------------------------------------------------------------------ bound a_0: computing statements of the function in S1_rigorous.py
def make_lemma_iplus(Ns):
    Lh = Ns.log() / 2  # L_*/2

    def lemma_U_iplus(lam, kap, kapm, n0D1, n0z, tol=arb(1e-12), detail=False):
        r = CA6.ORIG_LEMMA_U(lam, kap, kapm, n0D1, n0z, tol=tol, detail=False)  # a_1 (unchanged)
        P = CA6.natural_parts(lam, kap, kapm, n0D1, n0z)
        cbar, bAn, bAzn, bBn, dn = P["cbar"], P["bAn"], P["bAzn"], P["bBn"], P["dn"]
        EP1 = E + 1
        cA = SQPI * n0D1 + S2P * N1
        cB = SP2 * N1
        cstar = Lh * cA

        def w4(u):
            return (1 + u * u).sqrt().rsqrt()

        def Uz(u):
            return bAzn + SP2 * (1 + u) * (N1 * (EP1 + u).log() + N1) + dn(u, n0z)

        def phi0x(u):
            return (Uz(u) - Lh * (cA + cB * (1 + u))) * w4(u)

        phi0d = P["phi0d"]
        m0lo, m0ub = C4.sup_cf([phi0x, phi0d], ZERO, cbar, tol, positive=True)
        seg = arb.union(m0lo, m0ub)
        t1 = arb(T1)

        def kf(t):
            return t / (t * t + cbar * cbar).root(4)

        def hf(t):
            return (t + cbar) / (t * t + cbar * cbar).root(4)

        def bB_curve(t):
            return SP2 * (N1 * (kap * (EP1 * t + cbar)).log() + N1)

        k1, h1 = kf(ONE), hf(ONE)
        beta = (EP1 + cbar / t1).log() + 1 - Lh
        E_lo = kf(t1) * c.pos(bAzn - cstar) + kf(t1) * dn(cbar / t1, n0z) + hf(t1) * c.pos(bB_curve(t1))
        E_hi = k1 * c.pos(bAzn - cstar) + k1 * dn(cbar, n0z) + h1 * cB * c.pos(beta)
        cd = k1 * ((1 + cbar) * c.pos(bBn(cbar)) + c.pos(bAn) + dn(cbar, n0D1))
        curve = c.amax(c.amax(E_lo, E_hi), cd)
        skl = (kap * lam).sqrt()
        a0 = skl * c.amax(seg, curve)
        out = {"a1": r["a1"], "a0": a0, "seg": seg, "curve": curve, "E_lo": E_lo, "E_hi": E_hi, "c_d": cd,
               "beta_t1": beta, "c_star": cstar, "bAz": bAzn, "bA": bAn, "cbar": cbar, "skl": skl,
               "phi0x": phi0x, "phi0d": phi0d, "cA": cA, "cB": cB}
        return out

    return lemma_U_iplus


# ------------------------------------------------------------------ evaluation chain for C with X_0 as a parameter
def C_at_x0(par_fr, X0_fr, K, n0, tolU, estar=True):
    """Same chain as C_4d_A6sharp.C_at with X_0 as a parameter and the a_0 of make_lemma_iplus; returns also the leading part
    (C_lead) and the constant without the last term of the formula (C_cor)."""
    bf, lf, kf, Nf = par_fr
    lam, kap, Ns, b = A(lf), A(kf), A(Nf), A(bf)
    X0 = A(X0_fr)
    kapm = kap - 1 / Ns.sqrt()
    lemma = make_lemma_iplus(Ns)
    U = lemma(lam, kap, kapm, n0["D1"], n0["z"], tol=arb(tolU))
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": U["a1"], "a0": U["a0"],
           "w": 1 / (lam * Ns.sqrt()) + PI / kapm}
    sh = C4.sharp(par, K, Ns)
    m, mbr = C4.mb(b, lam)
    eta = C4.eta_star(Ns, K["C2m"])
    pref = C4.F1(b) * K["F2"] / ((1 - eta) ** 2) / m
    x0t = C4.X0_term(Ns, X0)
    Cv = pref * sh["K"] + x0t
    out = {"C": Cv, "C_cor": pref * sh["K"], "X0_term": x0t, "C_lead": pref * lam * U["a1"] ** 2 / 4,
           "pref": pref, "K": sh["K"], "a1": U["a1"], "a0": U["a0"], "s": sh["s"], "i": sh["i"], "j": sh["j"],
           "b": sh["b"], "i0": sh["i0"], "eta": eta, "m_b": m, "m_b_branch": mbr, "kapm": kapm, "U": U}
    if estar:
        cond, _, _ = C4.conditions_cheap(lam, kap, Ns, b, X0, K["C2m"])
        fm = C4.Forms()
        Qs = C4.build_Q(par, K, fm)
        es = C4.check_Estar(Qs, fm, Ns.log(), list(range(len(fm.reg))))
        cond = dict(cond)
        cond["C6"] = bool(es["all_ok"])
        out["cond"] = cond
        out["estar"] = {"forms_positive_all": all(es["forms_positive"].values()),
                        "Q": es["Q"], "n_forms": len(fm.reg),
                        "n_monomials": sum(v["n_monomials"] for v in es["Q"].values())}
        out["fm"], out["Qs"] = fm, Qs
    return out


def dec(x, k=12):
    return [str(c.dec_down(x, k)), str(c.dec_up(x, k))]


def upd(x, k=12):
    """Upper end rounded up to k decimals (float, for display only)."""
    r = c.dec_up(x, k)
    return int(r.p) / int(r.q)


def updec(x, k=12):
    """Upper end rounded up to k decimals, as an exact decimal string."""
    r = c.dec_up(x, k)
    v = int(r.p) * 10 ** k // int(r.q)
    s = "-" if v < 0 else ""
    v = abs(v)
    return f"{s}{v // 10 ** k}.{v % 10 ** k:0{k}d}"
