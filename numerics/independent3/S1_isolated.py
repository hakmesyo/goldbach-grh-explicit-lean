"""
S1 / (i+) -- isolated second program (definitions.md Version 1.5, criterion 4(b)).

What is new here (written from code/notes/S1_iplus_lemma.md sections 0-7 ONLY, and paper/sections/s7_arcs.tex):
  * lemmaU_iplus(): a1 unchanged; a0' = (kappa lambda)^{1/2} max(a0^{seg'}, E_lo, E_hi, c_d) with
      phi0'(u) = w(u) max(U_zeta(u) - (L_*/2) phitilde(u),  b_A + (1+u) b_B(u) + d_{n0D1}(u)),
      U_zeta(u) = b_A^zeta + sqrt(pi/2)(1+u)(n1 log(e+1+u) + n1) + d_{n0Z}(u),  phitilde(u) = c_A + c_B(1+u),
      E_lo, E_hi, c_d closed forms (note 3.5), t1 = 1/100000, beta(t1) = log(e+1+cbar/t1) + 1 - L_*/2.
    The max over [0, cbar] of each branch of phi0' is bounded by the same 1-D branch-and-bound as phi_1.
  * Regression: lemmaU() (old a0, paper Lemma 7.4 as printed) through the same C chain.
  * Float64 diagnostic (not a proof): sampled check that Gbar-majorant (1.1) <= (L/2)*2a1 + a0' at several N.
The C chain (sections 1-4 and 6 of this file) is taken unchanged from code/numerics/independent2/C_isolated.py,
whose original header follows.

---- original header of independent2/C_isolated.py ----
Isolated recomputation of the Theorem A constant C (Version 1.3 parameters, sharp form A6-natural).

Sources used for the formulas (and nothing else):
  paper/sections/s2_inputs.tex, s3_outline.tex (eq:C), s5_explicit.tex (L11, P3c, P3c*), s6_zeros.tex
  (Lemma G', A6 (a)-(d)), s7_arcs.tex (Lemma U with A6-natural, sigma_S), s8_variance.tex (A4, P4a, P4e, P4b),
  s9_chebyshev.tex (P5, P6, P7), appA_sharp.tex (Lemma A8, Table tab:sharp); code/notes/lemmas_4c_part4.md (A6-natural,
  Lemma U-natural).  Structure (not code) of code/numerics/independent/C_recheck.py was looked at.

Method choices that differ on purpose from the earlier programs:
  * arb working precision 160 bits;
  * n0^{D1}: one-variable reduction (paper Lemma G'(3) proof): for t >= 5/7 the ratio r^{D1} <= 1/2 + 0.22737;
    for t < 5/7 the ratio is maximal at t = 0, i.e. sup_y [P_q(5/7)]^+/(y+1), y = log q, computed by a 1-D
    branch-and-bound with a mean-value enclosure on [y0, Y1] and a closed tail bound for y >= Y1;
  * n0^zeta = 2B(e) in closed form (sup attained on the plateau, Lemma G'(3) proof);
  * z0 = Z^+_zeta(0) through the integration-by-parts form sqrt(pi) 2B(e) + int_e^inf W0 2B' dt (rigorous
    acb.integral + closed tail);  J_1(0) split into int w log(t+2) + c_L11 int w;
  * maxima of phi_1 and phi_0-natural by 1-D branch-and-bound with hand-coded derivative enclosures (no closed form).

Run:  <venv>/python.exe -B code/numerics/independent3/S1_isolated.py --seed 0 [--smoke]
The computation is deterministic; the seed is recorded only (no random numbers are used).
"""
import argparse
import hashlib
import heapq
import json
import math
import os
import platform
import sys
import time
from datetime import datetime

import numpy as np
import flint
from flint import arb, acb, fmpq, ctx

ap = argparse.ArgumentParser()
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--smoke", action="store_true", help="small cut P=10^5; output under --outroot")
ap.add_argument("--outroot", default=None)
args = ap.parse_args()

ctx.prec = 160
HERE = os.path.abspath(__file__)
ROOT = os.path.abspath(os.path.join(os.path.dirname(HERE), "..", "..", ".."))
STAMP = datetime.now().strftime("%Y%m%d-%H%M%S")
if args.smoke:
    base = args.outroot or os.path.join(os.environ.get("TEMP", "."), "S1_independent_smoke")
    OUTDIR = os.path.join(base, STAMP)
    PROG = os.path.join(base, "progress.txt")
else:
    OUTDIR = os.path.join(ROOT, "results", "S1_independent", STAMP)
    PROG = os.path.join(ROOT, "results", "_progress", "S1_independent.txt")
os.makedirs(OUTDIR, exist_ok=True)
os.makedirs(os.path.dirname(PROG), exist_ok=True)
LOG = open(os.path.join(OUTDIR, "log.txt"), "w", encoding="utf-8")
T0 = time.time()
START = datetime.now()
STAGES = ["sieve", "euler", "n0", "quadrature", "lemmaU", "assemble", "write"]


def log(m):
    s = f"[{time.time() - T0:9.2f}s] {m}"
    print(s, flush=True)
    LOG.write(s + "\n")
    LOG.flush()


def progress(stage, done=None, total=None, status="calisiyor"):
    now = datetime.now()
    k = STAGES.index(stage) if stage in STAGES else 0
    frac = (k + (done / total if done is not None and total else 0)) / len(STAGES)
    el = (now - START).total_seconds()
    eta = "-"
    if frac > 0.02:
        eta = datetime.fromtimestamp(START.timestamp() + el / frac).strftime("%Y-%m-%d %H:%M:%S") + " (TAHMIN)"
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: S1_independent  run={STAMP}\nasama: {stage}" + (f" {done}/{total}" if done is not None else "") +
                f"\ngenel ilerleme: {100 * frac:.1f}%\nbaslangic: {START:%Y-%m-%d %H:%M:%S}\n"
                f"son guncelleme: {now:%Y-%m-%d %H:%M:%S}\ntahmini bitis: {eta}\ndurum: {status}\n")


# ---------------------------------------------------------------- helpers
def Q(p, q=1):
    return arb(fmpq(p, q))


def hull(a, b):
    return arb(a).union(arb(b))


def fup(x):
    """float >= exact arb point x"""
    return math.nextafter(math.nextafter(float(x), math.inf), math.inf)


def fdown(x):
    return math.nextafter(math.nextafter(float(x), -math.inf), -math.inf)


def ppos(x):
    """enclosure of max(x,0)"""
    lo = x.lower()
    hi = x.upper()
    return hull(lo if lo > 0 else arb(0), hi if hi > 0 else arb(0))


def amax(x, y):
    lo = x.lower() if x.lower() > y.lower() else y.lower()
    hi = x.upper() if x.upper() > y.upper() else y.upper()
    return hull(lo, hi)


def amin(x, y):
    lo = x.lower() if x.lower() < y.lower() else y.lower()
    hi = x.upper() if x.upper() < y.upper() else y.upper()
    return hull(lo, hi)


def J(x):
    if isinstance(x, arb):
        return {"lower": float(x.lower()), "upper": float(x.upper()), "arb": x.str(25, radius=True),
                "upper_str": x.upper().str(20, radius=False)}
    return x


PI = arb.pi()
E = arb.const_e()
GAM = arb.const_euler()
SQPI = PI.sqrt()
SQ2PI = (2 / PI).sqrt()   # sqrt(2/pi)
SQPI2 = (PI / 2).sqrt()   # sqrt(pi/2)
LOG2 = arb(2).log()
n1 = 1 / PI

# ---------------------------------------------------------------- parameters (definitions.md Version 1.3)
b = Q(207, 50)
lam = Q(667, 1250)
kap = Q(3773, 10000)
NST_INT = 64670000000000
Nst = arb(NST_INT)
X0 = arb(4 * 10**18)
PCUT = 10**5 if args.smoke else 10**8
kapm = kap - 1 / Nst.sqrt()
M = {}  # metrics
log(f"python-flint {flint.__version__}, prec {ctx.prec}, P = {PCUT}, seed = {args.seed}")

# ---------------------------------------------------------------- 1. primes
progress("sieve")
sv = np.ones(PCUT + 1, dtype=np.bool_)
sv[:2] = False
for i in range(2, int(PCUT**0.5) + 1):
    if sv[i]:
        sv[i * i::i] = False
primes = np.flatnonzero(sv)
del sv
log(f"pi({PCUT}) = {len(primes)}")
M["pi(P)"] = int(len(primes))

# ---------------------------------------------------------------- 2. Euler products, C2^-, c_Lambda
progress("euler", 0, len(primes))
p8b = arb(1); phalf = arb(1); pT = arb(1); pg = arb(1); pC2 = arb(1); cl = arb(0)
for idx, pp in enumerate(primes.tolist()):
    p = arb(pp)
    pm = p - 1
    pm2 = pm * pm
    p8b *= 1 + 1 / (p * pm)
    phalf *= 1 + 1 / (pm * p.sqrt())
    pT *= 1 + (2 * p - 1) / (p * pm2)
    pg *= 1 + (4 * p - 3) / (p * pm2)
    if pp >= 3:
        pC2 *= 1 - 1 / pm2
    # c_Lambda partial sum: sum_{p^k <= P} log p * p^{-3k/2}
    lp = p.log()
    pk = pp
    s = arb(0)
    while pk <= PCUT:
        s += 1 / (arb(pk) * arb(pk).sqrt())
        pk *= pp
    cl += lp * s
    if idx % 400000 == 0:
        progress("euler", idx, len(primes))
        log(f"  euler {idx}/{len(primes)}")
Pc = arb(PCUT)
c8b = Pc / (Pc - 1) * p8b                    # A4(e)
chalf = (2 / (Pc - 1).sqrt()).exp() * phalf
cT = (2 / (Pc - 1)).exp() * pT
cg = (4 / (Pc - 1)).exp() * pg
C2m = (1 - 1 / Pc) * pC2                     # P5(c) lower bound
cLam = cl + 2 * (Pc.log() + 2) / Pc.sqrt()   # L11 tail
cL11 = cLam + PI.log() + PI / 2 + Q(76, 27)
log(f"c8b={c8b}\nchalf={chalf}\ncT={cT}\ncg={cg}\nC2-={C2m}\ncLambda={cLam}\ncL11={cL11}")

# c_e (P3c*(4)), M = 300
ce = arb(0)
for pp in primes.tolist():
    if pp > 300:
        break
    pk = pp
    while pk <= 300:
        ce += arb(pp).log() * (-arb(pk)).exp()
        pk *= pp
ce += (-arb(300)).exp() * (arb(300).log() + Q(1, 300))
f1 = amax(arb(1), ce)
cTh = arb(0)
for j in range(14):
    cTh += (-(arb(2) ** j)).exp()
cTh += 2 * (-(arb(2) ** 14)).exp()          # tail: sum_{j>=14} e^{-2^j} <= 2 e^{-2^14}
log(f"c_e={ce} f1={f1} c_Theta={cTh}")
M.update({"c_8b": c8b, "c_half": chalf, "c_T": cT, "c_g": cg, "C2_minus": C2m, "c_Lambda": cLam, "c_L11": cL11,
          "c_e": ce, "f_1": f1, "c_Theta": cTh})

# ---------------------------------------------------------------- 3. growth constants n0
progress("n0")
c022 = Q(22737, 100000)
c1567 = Q(1567, 1000)
lg19 = (Q(19, 14) / PI).log()       # log(19/(14 pi))
lg5 = (Q(5, 14) / PI).log()         # log(5/(14 pi))
A0c = 5 / (7 * PI) + c022


def P57(y):
    """P_q(5/7) as a function of y = log q (D1 majorant at t = 5/7)."""
    ell = y + lg19
    return 5 / (7 * PI) * (y + lg5 - 1) + Q(1, 4) + c022 * ell + 2 * (1 + ell).log() - Q(1, 2)


def P57d(y):
    ell = y + lg19
    return A0c + 2 / (1 + ell)


def rD1(y):
    return P57(y) / (y + 1)


def rD1d(y):
    return (P57d(y) * (y + 1) - P57(y)) / (y + 1) ** 2


def bb1(f, df, a, bnd, tol, init=64, maxit=200000, positive_part=False):
    """rigorous upper bound of sup_{[a,bnd]} f by branch-and-bound; mean-value enclosure f(m)+f'(X)(X-m)."""
    def ub(lo, hi):
        X = hull(arb(lo), arb(hi))
        m = arb((lo + hi) / 2)
        v1 = f(X).upper()
        v2 = (f(m) + df(X) * (X - m)).upper()
        ok1 = v1.is_finite()
        ok2 = v2.is_finite()
        if not ok1 and not ok2:
            return arb("inf")
        if not ok2:
            return v1
        if not ok1:
            return v2
        return v1 if v1 < v2 else v2

    pts = np.linspace(a, bnd, init + 1)
    heap = []
    best = None
    bestu = None
    for i in range(init):
        u = ub(pts[i], pts[i + 1])
        heapq.heappush(heap, (-float(u), float(pts[i]), float(pts[i + 1]), u))
    it = 0
    while True:
        negu, lo, hi, u = heapq.heappop(heap)
        mid = 0.5 * (lo + hi)
        v = f(arb(mid)).lower()
        if best is None or v > best:
            best, bestu = v, mid
        if float(u) - float(best) <= tol or it >= maxit or not (lo < mid < hi):
            heapq.heappush(heap, (negu, lo, hi, u))
            break
        it += 1
        for (l2, h2) in ((lo, mid), (mid, hi)):
            u2 = ub(l2, h2)
            heapq.heappush(heap, (-float(u2), l2, h2, u2))
    top = max((h[3] for h in heap), key=lambda z: float(z))
    # exact max over all remaining boxes (arb comparison)
    for h in heap:
        if h[3] > top:
            top = h[3]
    if positive_part and top < 0:
        top = arb(0)
    return top, best, bestu, it


# Version 1.4 (D1_used; Lean NplusD1): N+_q(t) = max(0, P_q(max(t, 5/7))) for every ell, so the search starts at
# q = 3 (y = log 3).  Former line (removed 2026-11-28, results/Nplus_update/20261128-003312):
#   y0 = c1567 - lg19   (below y0: ell <= 1.567, N^+ = 0)
y0 = arb(3).log()
Y1 = 2000.0
supD1_ub, supD1_lb, supD1_arg, itD1 = bb1(rD1, rD1d, fdown(y0.lower()), Y1, 1e-13)
# tail y >= Y1:  rD1 = A0c + (Kc + 2 log(1+ell))/(y+1),  Kc = P57(y) - A0c*y - 2log(1+ell) - A0c  (constant)
Kc = 5 / (7 * PI) * (lg5 - 1) + Q(1, 4) + c022 * lg19 - Q(1, 2) - A0c
YY = arb(Y1)
tailD1 = A0c + abs(Kc) / (YY + 1) + 2 * (YY + 1).log() / (YY + 1)   # 1+ell <= y+1 and log x/x decreasing for x>=e
assert float(lg19.upper()) < 0
bound_t_ge57 = Q(1, 2) + c022
lower_limit = A0c
n0D1_box = amax(amax(supD1_ub, tailD1), bound_t_ge57)
log(f"n0D1: sup_y upper={supD1_ub} lower={supD1_lb} at y={supD1_arg} (q={math.exp(supD1_arg):.6g}), it={itD1}; "
    f"tail(y>={Y1})<={tailD1}; t>=5/7 bound={bound_t_ge57}")
# zeta: n0^zeta = 2B(e) = 2(0.112 + 3.77417 - e/(2pi) log(2pi))
c112 = Q(112, 1000); c12567 = Q(12567, 100000); c377 = Q(377417, 100000)


def Bz(t):
    lt = t.log()
    return t / (2 * PI) * (t / (2 * PI * E)).log() + c112 * lt + c12567 * lt.log() + c377


n0Z_exact = 2 * Bz(E)
log(f"2B(e) = {n0Z_exact}")
# check B > 0 on [e, 2 pi e] (for t >= 2 pi e all terms are >= 0)
grid = np.linspace(float(E.lower()), float((2 * PI * E).upper()) + 1e-9, 3001)
Bmin = None
for i in range(len(grid) - 1):
    lo_ = arb(grid[i]) if i > 0 else E
    v = Bz(hull(lo_, arb(grid[i + 1]))).lower()
    Bmin = v if Bmin is None or v < Bmin else Bmin
assert Bmin > 0
log(f"min B on [e, 2 pi e] >= {Bmin}")
n0D1_tab = Q(372453, 500000)
n0Z_tab = Q(3091053, 500000)
assert n0D1_box.upper() <= n0D1_tab.lower() and n0Z_exact.upper() <= n0Z_tab.lower()
M.update({"n0D1_sup_y_upper": supD1_ub, "n0D1_sup_y_attained_lower": supD1_lb, "n0D1_tail_y_ge_Y1": tailD1,
          "n0D1_bound_t_ge_5/7": bound_t_ge57, "n0D1_box": n0D1_box, "n0D1_lower_limit_5/(7pi)+0.22737": lower_limit,
          "n0Z_2B(e)": n0Z_exact, "B_min_[e,2pi e]": Bmin, "n0D1_table": n0D1_tab, "n0Z_table": n0Z_tab})

# ---------------------------------------------------------------- 4. quadratures z0, J1(0)
progress("quadrature")
TQ = 36
PIc = acb(PI)


def integ_z(t, analytic):
    # W0(t) * 2B'(t),  W0 = sqrt(pi) cosh(pi t)^{-1/2},  2B' = log(t/2pi)/pi + 0.224/t + 0.25134/(t log t)
    w = acb(SQPI) * (acb(-0.5) * (PIc * t).cosh().log(analytic=analytic)).exp()
    lt = t.log(analytic=analytic)
    d = (t / (2 * PIc)).log(analytic=analytic) / PIc + acb(2 * c112) / t + acb(2 * c12567) / (t * lt)
    return w * d


Iz = acb.integral(integ_z, acb(E), acb(TQ), rel_tol=arb(2) ** -90, eval_limit=10**7)
aa = PI / 2
# tail: W0 <= sqrt(2 pi) e^{-pi t/2};  |2B'| <= t/pi + 1 for t >= 36 ; int_T^inf e^{-a t}(t/pi+1) = e^{-aT}((T/a+1/a^2)/pi+1/a)
tz = (2 * PI).sqrt() * (-aa * TQ).exp() * ((arb(TQ) / aa + 1 / aa**2) / PI + 1 / aa)
z0 = SQPI * n0Z_exact + Iz.real + hull(-tz, tz)
log(f"z0 = {z0} (int part {Iz.real}, tail +-{tz})")


def integ_w(t, analytic):
    return 1 / ((PIc * t).cosh().sqrt(analytic=analytic) * (acb(Q(1, 4)) + t * t).sqrt(analytic=analytic))


def integ_wl(t, analytic):
    return (t + 2).log(analytic=analytic) * integ_w(t, analytic)


Iw = acb.integral(integ_w, acb(0), acb(TQ), rel_tol=arb(2) ** -90, eval_limit=10**7).real
Iwl = acb.integral(integ_wl, acb(0), acb(TQ), rel_tol=arb(2) ** -90, eval_limit=10**7).real
# tails: (cosh)^{-1/2} <= sqrt2 e^{-pi t/2}, (1/4+t^2)^{-1/2} <= 1/t <= 1/T, log(t+2) <= t
tw = arb(2).sqrt() / TQ * (2 / PI) * (-aa * TQ).exp()
twl = arb(2).sqrt() / TQ * (-aa * TQ).exp() * (arb(TQ) / aa + 1 / aa**2)
J10 = ((Iwl + hull(0, twl)) + cL11 * (Iw + hull(0, tw))) / SQPI
log(f"J1(0) = {J10}")
M.update({"z0": z0, "J1(0)": J10, "quad_T": TQ})

# ---------------------------------------------------------------- 5. Lemma U (with A6-natural)
progress("lemmaU")
cbar = 2 * PI * lam / kapm**2
lk = kap.log()


def lemmaU(nD, nZ, tol=1e-13):
    cA = SQPI * nD + SQ2PI * n1
    cB = SQPI2 * n1
    lnat = (1 + 2 / (PI * E)).log()
    bA = SQPI * nD * (1 + lk) + SQ2PI * (n1 * (lk + (E + 2 / PI).log()) + n1) + SQPI2 * nD * lnat
    bAz = SQPI * nZ + SQ2PI * (n1 * (E + 2 / PI).log() + n1) + SQPI2 * nZ * lnat

    def bB(u):
        return SQPI2 * (n1 * (kap * (E + 1 + u)).log() + n1)

    def bBd(u):
        return SQPI2 * n1 / (E + 1 + u)

    def dn(n, u):
        return SQPI2 * n * (1 + (1 + u) / E).log()

    def dnd(n, u):
        return SQPI2 * n / (E + 1 + u)

    def w(u):
        return (1 + u * u) ** Q(-1, 4)

    def wd(u):
        return -u / 2 * (1 + u * u) ** Q(-5, 4)

    phi1 = lambda u: w(u) * (cA + cB * (1 + u))
    phi1d = lambda u: wd(u) * (cA + cB * (1 + u)) + w(u) * cB

    def mk(A, n):
        g = lambda u: (1 + u) * bB(u) + A + dn(n, u)
        gd = lambda u: bB(u) + (1 + u) * bBd(u) + dnd(n, u)
        return (lambda u: w(u) * g(u)), (lambda u: wd(u) * g(u) + w(u) * gd(u))

    fz, fzd = mk(bAz, nZ)
    fd, fdd = mk(bA, nD)
    cu = fup(cbar.upper())
    m1, m1l, m1arg, it1 = bb1(phi1, phi1d, 0.0, cu, tol)
    mz, mzl, mzarg, itz = bb1(fz, fzd, 0.0, cu, tol)
    md, mdl, mdarg, itd = bb1(fd, fdd, 0.0, cu, tol)
    seg = ppos(amax(mz, md))
    curve = (1 + cbar**2) ** Q(-1, 4) * ((1 + cbar) * ppos(bB(cbar)) + amax(bAz + dn(nZ, cbar), ppos(bA) + dn(nD, cbar)))
    a1 = (kap * lam).sqrt() / 2 * m1
    a0 = (kap * lam).sqrt() * amax(seg, curve)
    info = {"c_A": cA, "c_B": cB, "b_A": bA, "b_A_zeta": bAz, "b_B(cbar)": bB(cbar), "max_phi1": m1,
            "max_phi1_lower": m1l, "argmax_phi1_approx": m1arg, "max_phi0_zeta_branch": mz, "max_phi0_zeta_lower": mzl,
            "argmax_phi0_zeta_approx": mzarg, "max_phi0_D1_branch": md, "argmax_phi0_D1_approx": mdarg,
            "a0_seg_entry": seg, "a0_curve_entry": curve, "a0_active": "segment" if seg.upper() > curve.upper() else "curve",
            "phi0_active_branch": "zeta" if mz.upper() > md.upper() else "D1", "bb_iterations": [it1, itz, itd]}
    return a1, a0, info


# ---------------------------------------------------------------- 5'. Lemma U under (i+)  (code/notes/S1_iplus_lemma.md 1-3)
Lst = Nst.log()                 # L_* = log N_*
T1 = Q(1, 100000)               # t_1 (note section 5, fixed before computation)


def lemmaU_iplus(nD, nZ, tol=1e-13):
    cA = SQPI * nD + SQ2PI * n1
    cB = SQPI2 * n1
    cstar = Lst / 2 * cA
    lnat = (1 + 2 / (PI * E)).log()
    # b_A(t), b_B(t,u): b_A, b_B(u) with kappa replaced by t*kappa (paper Lemma 7.4 proof)
    def bA_t(t):
        lk_t = (t * kap).log()
        return SQPI * nD * (1 + lk_t) + SQ2PI * (n1 * (lk_t + (E + 2 / PI).log()) + n1) + SQPI2 * nD * lnat

    def bB_t(t, u):
        return SQPI2 * (n1 * (t * kap * (E + 1 + u)).log() + n1)

    bA = bA_t(arb(1))
    bAz = SQPI * nZ + SQ2PI * (n1 * (E + 2 / PI).log() + n1) + SQPI2 * nZ * lnat

    def bB(u):
        return bB_t(arb(1), u)

    def bBd(u):
        return SQPI2 * n1 / (E + 1 + u)

    def dn(n, u):
        return SQPI2 * n * (1 + (1 + u) / E).log()

    def dnd(n, u):
        return SQPI2 * n / (E + 1 + u)

    def w(u):
        return (1 + u * u) ** Q(-1, 4)

    def wd(u):
        return -u / 2 * (1 + u * u) ** Q(-5, 4)

    def Uz(u):        # U_zeta(u)
        return bAz + SQPI2 * (1 + u) * (n1 * (E + 1 + u).log() + n1) + dn(nZ, u)

    def Uzd(u):
        return SQPI2 * (n1 * (E + 1 + u).log() + n1) + SQPI2 * (1 + u) * n1 / (E + 1 + u) + dnd(nZ, u)

    def phit(u):      # phitilde(u)
        return cA + cB * (1 + u)

    # zeta branch of phi0': w(u) (U_zeta(u) - (L_*/2) phitilde(u))
    gz = lambda u: Uz(u) - Lst / 2 * phit(u)
    gzd = lambda u: Uzd(u) - Lst / 2 * cB
    fz = lambda u: w(u) * gz(u)
    fzd = lambda u: wd(u) * gz(u) + w(u) * gzd(u)
    # D1 branch: w(u) (b_A + (1+u) b_B(u) + d_{n0D1}(u))  (= y(1,u))
    gd = lambda u: bA + (1 + u) * bB(u) + dn(nD, u)
    gdd = lambda u: bB(u) + (1 + u) * bBd(u) + dnd(nD, u)
    fd = lambda u: w(u) * gd(u)
    fdd = lambda u: wd(u) * gd(u) + w(u) * gdd(u)
    phi1 = lambda u: w(u) * phit(u)
    phi1d = lambda u: wd(u) * phit(u) + w(u) * cB

    cu = fup(cbar.upper())
    m1, m1l, m1arg, it1 = bb1(phi1, phi1d, 0.0, cu, tol)
    mz, mzl, mzarg, itz = bb1(fz, fzd, 0.0, cu, tol)
    md, mdl, mdarg, itd = bb1(fd, fdd, 0.0, cu, tol)
    seg = ppos(amax(mz, md))                      # a0^{seg'} = max_u [phi0'(u)]^+

    # curve (note 3.5)
    kk = lambda t: t * (t * t + cbar**2) ** Q(-1, 4)
    hh = lambda t: (t + cbar) * (t * t + cbar**2) ** Q(-1, 4)
    one = arb(1)
    c_d = kk(one) * ((1 + cbar) * ppos(bB(cbar)) + ppos(bA) + dn(nD, cbar))
    beta1 = (E + 1 + cbar / T1).log() + 1 - Lst / 2
    bB_t1 = bB_t(T1, cbar / T1)
    E_lo = kk(T1) * ppos(bAz - cstar) + kk(T1) * dn(nZ, cbar / T1) + hh(T1) * ppos(bB_t1)
    E_hi = kk(one) * ppos(bAz - cstar) + kk(one) * dn(nZ, cbar) + hh(one) * cB * ppos(beta1)
    curve = amax(amax(E_lo, E_hi), c_d)
    a1 = (kap * lam).sqrt() / 2 * m1
    a0p = (kap * lam).sqrt() * amax(seg, curve)
    entries = {"seg": seg, "E_lo": E_lo, "E_hi": E_hi, "c_d": c_d}
    active = max(entries, key=lambda k_: float(entries[k_].upper()))
    info = {"c_A": cA, "c_B": cB, "L_star": Lst, "c_star": cstar, "b_A": bA, "b_A_zeta": bAz, "b_A_zeta_minus_c_star": bAz - cstar,
            "b_B(cbar)": bB(cbar), "cbar": cbar, "t1": T1, "beta(t1)": beta1, "b_B(t1,cbar/t1)": bB_t1,
            "k(t1)": kk(T1), "h(t1)": hh(T1), "k(1)": kk(one), "h(1)": hh(one),
            "max_phi1": m1, "argmax_phi1_approx": m1arg,
            "max_phi0p_zeta_branch": mz, "max_phi0p_zeta_attained_lower": mzl, "argmax_phi0p_zeta_approx": mzarg,
            "max_phi0p_D1_branch": md, "max_phi0p_D1_attained_lower": mdl, "argmax_phi0p_D1_approx": mdarg,
            "a0_seg_prime": seg, "E_lo": E_lo, "E_hi": E_hi, "c_d": c_d, "a0_curve_prime": curve,
            "a0_active_entry": active, "bb_iterations": [it1, itz, itd]}
    # helpers for the float diagnostic
    info["_fns"] = {"Uz": Uz, "phit": phit, "bA_t": bA_t, "bB_t": bB_t, "dn": dn, "w": w}
    return a1, a0p, info


def float_check(a1, a0p, fns, nD, Nlist, nt=400, nu=400):
    """Float64 diagnostic (NOT rigorous): on R_N sample (t,u) and compare
    G(t,u) := (t k l)^{1/2} w(u) max(U_zeta(u), (L/2) phitilde(u) + y(t,u))  [majorant (1.1)]
    with the claimed bound a1 L + a0'.  Returns the max of G - (a1 L + a0') over the samples."""
    sk = math.sqrt(float(kap) * float(lam))
    cb = float(cbar)
    worst = {}
    for Nv in Nlist:
        L = math.log(Nv)
        tmin = 1 / (float(kap) * math.sqrt(Nv))
        best = -1e300
        arg = None
        for i in range(nt + 1):
            t = math.exp(math.log(tmin) + (0 - math.log(tmin)) * i / nt)
            tt = arb(t)
            ub = cb / t
            for j in range(nu + 1):
                u = ub * j / nu
                ua = arb(u)
                yv = fns["bA_t"](tt) + (1 + ua) * fns["bB_t"](tt, ua) + fns["dn"](nD, ua)
                zd = arb(L) / 2 * fns["phit"](ua) + yv
                zz = fns["Uz"](ua)
                G = (tt * kap * lam).sqrt() * fns["w"](ua) * amax(zz, zd)
                d = float(G.mid()) - (float(a1.mid()) * L + float(a0p.mid()))
                if d > best:
                    best, arg = d, (t, u)
        worst[f"{Nv:.4g}"] = {"max_G_minus_bound": best, "at_t_u": arg}
    return worst


# ---------------------------------------------------------------- 6. sharp quantities and C
def Jsh(Aq, Pp):
    return (Aq * (4 + 2 / E + Pp) + Pp**2 / 2 + Pp / E + 2 / E) / (2 * PI).sqrt()


def frak_a(q_log, n):   # A6 a_{q,n} with log q given (old A6)
    s = 2 / PI
    return SQPI * n * (q_log + 1) + SQPI2 * s * (n1 * (q_log + (E + s).log()) + n1 + n / E)


def frak_z(q_log, n):
    s = 2 / PI
    return SQPI * n * (q_log + 1) + 2 * SQPI2 * s * (n1 * (q_log + (E + s).log()) + n1 + n / E)


def sharp(N, a1, a0, nD, nZ):
    nV = amax(nD, nZ)
    L = N.log()
    lla = L + lam.log()
    Lk = L / 2 + kap.log()
    lm = 1 + lla
    lnn = 1 + L + (2 * kap**2 / PI).log()
    ri = 1 / Nst.sqrt()
    As = L / 2 + (2 * PI * lam / kapm + ri).log()
    Es = L / 2 + (PI * lam / kapm + (E + 1) * ri).log()
    Ps = L / 2 + (PI * lam / kapm + ri).log()
    Ls = L / 2 + ((E + 1) * kap + PI * lam / kapm).log()
    Pas = L / 2 + (2 * PI * lam / kap + ri).log()
    ws = 1 / (lam * Nst.sqrt()) + PI / kapm
    Th = Lk / LOG2 * lla + cTh * Lk
    aJ = arb(3).log() + cL11
    cA = SQPI * nD + SQ2PI * n1
    cZ = SQPI * nD + 2 * SQ2PI * n1
    Rsh = lambda l: f1 + (cZ * l + frak_z(arb(0), nV)) + Jsh(l + aJ, arb(0))
    R1 = f1 + z0 + J10
    d0 = f1 + z0 + 2 * J10
    sigS = kap.sqrt() * N ** Q(1, 4) * (Rsh(Lk) + lla + PI / 2 + Th) \
        + N ** Q(-1, 4) * (kap / lam + 2 * PI / kap).sqrt() * Jsh(Lk + aJ, Pas) \
        + Th + kap / PI * N.sqrt() * (1 + Lk / LOG2)
    s_sh = a1 + a0 / L + sigS / (N ** Q(3, 4) * L)
    l2 = L + (lam / 2).log()
    eA1 = (lam * N / 2).sqrt() * (4 / E + z0 * (3 * l2 + 1 / E)) + 2 * arb(2).sqrt() * z0 / E \
        + d0 * (3 * l2 + 1 / E) + 2 * d0 / E * (2 / (lam * N)).sqrt() + 2 + ce
    XZ = 3 * frak_a(arb(0), nZ) * c8b / PI * (lam * N).sqrt() * (1 + Lk) \
        + 2 * chalf * lam / kapm.sqrt() * N ** Q(3, 4) * (n1 * Es + n1 + nZ / E)
    h1 = R1 + ws.sqrt() * N ** Q(-1, 4) * Jsh(aJ, Ps)
    Xh = c8b / PI * As * (1 + Lk) * (Th + h1)
    XTh = c8b / PI * As * kap * N.sqrt() * (lla + cTh * Lk)
    eI = eA1 + lam * N.sqrt() / (8 * kapm) + 2 * (XZ + Xh + XTh)
    i0 = lam / 2 * ((lam / (2 * kapm)).log() - 2 * GAM - Q(1, 4)) + c8b * kap**2 / PI**2
    i_sh = lam / 4 + ppos(i0) / L + eI / (N * L)
    ash = cA * Lk + frak_a(arb(0), nV)
    lsh = n1 * Ls + n1 + nV / E
    JZ = 2 * lam**2 * N**2 / PI * c8b * (1 + Lk) * (ash + SQPI * lsh * As.sqrt()) ** 2
    hQ = Rsh(Lk) + lla + PI / 2 + ws.sqrt() * N ** Q(-1, 4) * Jsh(Lk + aJ, Ps) + 2 * Th
    JH = lam * N / 2 * c8b * (1 + Lk) * hQ**2
    j_sh = 2 * (JZ.sqrt() + JH.sqrt()) / (N ** Q(5, 4) * L ** Q(3, 2))
    B1 = 4 * cT**2 * cg / (kapm**2 * N) * (lam * N) ** 3 * (lm**3 / E**2 + Q(15, 8) * lm**2 * (lm + 3))
    B2 = 2 * cT**2 * cg * kap**4 * N**2 / PI**5 * (14 * lnn**3 + 12 * lnn**2 + 24 * lnn + 24)
    b_sh = (B1.sqrt() + B2.sqrt()) / (N ** Q(5, 4) * L ** Q(3, 2))
    K = (s_sh * i_sh.sqrt() + j_sh + b_sh) ** 2
    forms = {"B1": L, "B2": l2, "B3": lla, "B4": Lk, "B5": lm, "B6": lnn, "B7": As, "B8": Es, "B9": Ps, "B10": Ls, "B11": Pas}
    return {"L": L, "sigma_S": sigS, "s": s_sh, "eps_A1": eA1, "X_Z": XZ, "h_1": h1, "X_h": Xh, "X_Theta": XTh,
            "eps_I": eI, "i0": i0, "i": i_sh, "J_Z": JZ, "h_Q": hQ, "J_H": JH, "j": j_sh, "B_1": B1, "B_2": B2,
            "b": b_sh, "K": K, "R1": R1, "d0": d0, "forms": forms}


def g6(x):
    return 2 * arb(4).log() * x.sqrt() * x.log() + 4 * x ** Q(1, 3) * x.log() ** 2


def constC(K):
    F1 = 1 / (1 - b ** Q(-1, 2))
    F2 = 1 / C2m**2
    mb = amin(4 / b**2 * (-2 / (b * lam)).exp(), 4 * (-2 / lam).exp())
    F3 = 1 / mb
    eta = g6(Nst) / (2 * C2m * Nst)
    assert eta < 1
    pre = F1 * F2 / (1 - eta) ** 2 * F3
    tail = Nst / (2 * X0.sqrt() * X0.log() ** 3)
    return {"F1": F1, "F2": F2, "m_b": mb, "F3": F3, "eta_star": eta, "prefactor": pre, "N_term": tail,
            "C": pre * K + tail}


results = {}
diag = {}
# full precision: n0 = Table rationals (note section 5); "regression" = (i+) off, "iplus" = (i+) on
for label in ("regression_old_a0", "iplus"):
    nD, nZ = n0D1_tab, n0Z_tab
    progress("lemmaU")
    if label == "iplus":
        a1, a0, info = lemmaU_iplus(nD, nZ)
        fns = info.pop("_fns")
        log(f"[{label}] a1={a1} a0'={a0} active entry={info['a0_active_entry']}")
        for k_ in ("a0_seg_prime", "max_phi0p_zeta_branch", "max_phi0p_D1_branch", "E_lo", "E_hi", "c_d", "beta(t1)",
                   "b_A_zeta_minus_c_star", "b_B(t1,cbar/t1)"):
            log(f"[{label}]   {k_} = {info[k_]}")
        log(f"[{label}]   argmax D1 branch ~ {info['argmax_phi0p_D1_approx']}, zeta branch ~ {info['argmax_phi0p_zeta_approx']}")
        progress("lemmaU", 1, 2)
        if not args.smoke:
            diag = float_check(a1, a0, fns, nD, [float(NST_INT), 1e16, 1e18, 4e18], nt=150, nu=150)
        else:
            diag = float_check(a1, a0, fns, nD, [float(NST_INT)], nt=20, nu=20)
        log(f"[{label}] float diagnostic max(G - (a1 L + a0')) by N: {diag}")
    else:
        a1, a0, info = lemmaU(nD, nZ)
        log(f"[{label}] a1={a1} a0={a0} active={info['a0_active']}/{info['phi0_active_branch']} "
            f"argmax phi0 ~ {info['argmax_phi0_zeta_approx']}")
    progress("assemble")
    S = sharp(Nst, a1, a0, nD, nZ)
    CC = constC(S["K"])
    lead = CC["prefactor"] * lam * a1**2 / 4
    log(f"[{label}] s={S['s']} i={S['i']} j={S['j']} b={S['b']} K={S['K']}")
    log(f"[{label}] C = {CC['C']}  upper = {CC['C'].upper().str(20, radius=False)}")
    # conditions (C1)-(C4), (C7) and base forms at L_* (positivity part of (C6))
    cond = {"C1": bool(lam > 0 and kap > 0 and b > 1), "C2": bool(lam * Nst >= 4),
            "C3": bool(kap * Nst.sqrt() >= 2 and kapm > 0), "C4": bool(Nst >= E**3 and CC["eta_star"] < 1),
            "C7": bool(X0 >= Nst), "base_forms_positive_at_Lstar": all(bool(v > 0) for v in S["forms"].values())}
    results[label] = {"n0D1": nD, "n0Z": nZ, "a1": a1, "a0": a0, "lemmaU": info, "sharp": S, "C_parts": CC,
                      "C": CC["C"], "C_lead": lead, "conditions": cond}

progress("write")
out = {"run": STAMP, "seed": args.seed, "smoke": args.smoke,
       "parameters": {"b": "207/50", "lambda": "667/1250", "kappa": "3773/10000", "N_star": NST_INT, "X0": "4e18",
                      "P_cut": PCUT, "M_c_e": 300, "arb_prec": ctx.prec, "quad_T": TQ, "n1": "1/pi"},
       "metrics": {k: J(v) for k, v in M.items()}, "runs": {}}
for label, R in results.items():
    d = {"n0D1": J(R["n0D1"]), "n0Z": J(R["n0Z"]), "a1": J(R["a1"]), "a0": J(R["a0"]),
         "lemmaU": {k: J(v) for k, v in R["lemmaU"].items()},
         "sharp": {k: J(v) for k, v in R["sharp"].items() if k != "forms"},
         "base_forms_at_Lstar": {k: J(v) for k, v in R["sharp"]["forms"].items()},
         "C_parts": {k: J(v) for k, v in R["C_parts"].items()}, "C": J(R["C"]), "C_lead": J(R["C_lead"]),
         "conditions": R["conditions"],
         "C_rigorous_upper": R["C"].upper().str(20, radius=False)}
    out["runs"][label] = d
out["parameters"].update({"t1": "1/100000", "n0D1": "372453/500000", "n0Z": "3091053/500000", "k": 3})
out["primary"] = "iplus"
CI = results["iplus"]["C"]
CR = results["regression_old_a0"]["C"]
out["C_new_upper"] = CI.upper().str(25, radius=False)
out["a0_prime"] = J(results["iplus"]["a0"])
out["a0_prime_upper"] = results["iplus"]["a0"].upper().str(25, radius=False)
out["C_regression_upper"] = CR.upper().str(25, radius=False)
# regression references: definitions.md Version 1.3 (main full-precision value) and the earlier isolated run (claims 143)
ref_main = Q(2174143521563, 500000000000)
ref_iso2 = arb("4.3482870422423011034")
out["regression"] = {
    "ref_definitions_v1.3_full": "2174143521563/500000000000 = 4.348287043126",
    "ref_independent2_C_isolated_20261128-004312": "4.3482870422423011034",
    "rel_diff_vs_v1.3": float(((CR.upper() - ref_main) / ref_main).mid()),
    "abs_diff_vs_independent2": float((CR.upper() - ref_iso2).mid()),
    "pass_rel_1e-6_vs_v1.3": bool(abs((CR.upper() - ref_main) / ref_main) < arb("1e-6")),
    "identical_to_independent2_20digits": CR.upper().str(20, radius=False) == "4.3482870422423011034"}
out["float_diagnostic_not_rigorous"] = diag
log(f"C_new upper = {out['C_new_upper']}; a0' upper = {out['a0_prime_upper']}; regression C upper = {out['C_regression_upper']}")
log(f"regression: {out['regression']}")
with open(os.path.join(OUTDIR, "metrics.json"), "w", encoding="utf-8") as f:
    json.dump(out, f, indent=1, ensure_ascii=False)


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


with open(os.path.join(OUTDIR, "command.txt"), "w", encoding="utf-8") as f:
    f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
with open(os.path.join(OUTDIR, "seeds.txt"), "w", encoding="utf-8") as f:
    f.write(f"seed={args.seed} (deterministic computation; no random numbers used)\n")
with open(os.path.join(OUTDIR, "env.txt"), "w", encoding="utf-8") as f:
    f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
            f"python-flint {flint.__version__}\nnumpy {np.__version__}\narb prec {ctx.prec}\n"
            f"sha256 {HERE} {sha(HERE)}\n")
log(f"wrote {OUTDIR}")
progress("write", status=f"bitti; C_new_upper(iplus) = {out['C_new_upper']}; regression = {out['C_regression_upper']}")
LOG.close()
