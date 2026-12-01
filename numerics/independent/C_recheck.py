"""
Independent recomputation of the Theorem A constant C (Faz 4d recheck).

Written ONLY from the lemma notes (code/notes/lemmas_4c_part3.md Rev. 3 §9, §13, §5R, §4R, A6^sp, A8,
§6, §12; lemmas_4c_part2.md §5-§7; lemmas_4c_part1.md P3c(3), P3d; lemmas_4b.md P5(c), P6, P7, L11).
No file under code/numerics/ (other than this one) and no results/4d_C output was read.

Rigour: python-flint arb interval arithmetic. Every input constant that the notes define through a
rigorous upper bound (c_Lambda, c_e, Euler products with cut P, n_0 via compact box) is taken as that upper
bound; C_2^- as the P5(c) lower bound. All quantities are nondecreasing in the upper-bound inputs and
nonincreasing in C_2^-, so the upper endpoint of the final arb enclosure of C is a rigorous upper bound.

Run:  <venv>/python -B C_recheck.py
"""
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

ctx.prec = 128

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
STAMP = datetime.now().strftime("%Y%m%d-%H%M%S")
SMOKE = os.environ.get("CRECHECK_SMOKE_DIR")  # smoke test only: small cut, output outside results/
OUTDIR = os.path.join(SMOKE, STAMP) if SMOKE else os.path.join(ROOT, "results", "4d_C_recheck", STAMP)
PROGRESS = os.path.join(SMOKE, "progress.txt") if SMOKE else os.path.join(ROOT, "results", "_progress", "4d_C_recheck.txt")
os.makedirs(OUTDIR, exist_ok=True)
LOGF = open(os.path.join(OUTDIR, "log.txt"), "w", encoding="utf-8")
T0 = time.time()


def log(msg):
    line = f"[{time.time() - T0:8.1f}s] {msg}"
    print(line, flush=True)
    LOGF.write(line + "\n")
    LOGF.flush()


def progress(msg):
    with open(PROGRESS, "w", encoding="utf-8") as f:
        f.write(f"{datetime.now().isoformat()} run={STAMP} {msg}\n")


# ----------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------
def A(x):
    """exact arb from int / fmpq / str rational."""
    if isinstance(x, str):
        return arb(fmpq(*map(int, x.split("/")))) if "/" in x else arb(int(x))
    if isinstance(x, fmpq):
        return arb(x)
    return arb(x)


PI = arb.pi()
E = arb.const_e()
EUL = arb.const_euler()
LOG2 = arb(2).log()
SQPI = PI.sqrt()
S2PI = (2 / PI).sqrt()  # sqrt(2/pi)
SPI2 = (PI / 2).sqrt()  # sqrt(pi/2)


def ival(lo, hi):
    return arb(lo).union(arb(hi))


def pos(x):
    """enclosure of max(0,x)."""
    lo, hi = x.lower(), x.upper()
    lo = lo if lo > 0 else arb(0)
    hi = hi if hi > 0 else arb(0)
    return ival(lo, hi)


def amax(*xs):
    lo = xs[0].lower()
    hi = xs[0].upper()
    for x in xs[1:]:
        if x.lower() > lo:
            lo = x.lower()
        if x.upper() > hi:
            hi = x.upper()
    return ival(lo, hi)


def up(x):
    return x.upper()


def fl(x):
    return float(x.mid())


def jd(x):
    """json description of an arb."""
    if isinstance(x, arb):
        lo = float(x.lower())
        hi = float(x.upper())
        lo = math.nextafter(lo, -math.inf)
        hi = math.nextafter(hi, math.inf)
        return {"mid": float(x.mid()), "lower": lo, "upper": hi, "arb": x.str(20, radius=True)}
    return x


# ----------------------------------------------------------------------------------------------
# parameters (prereg selected point, given in the task)
# ----------------------------------------------------------------------------------------------
P_b = fmpq(207, 50)
P_lam = fmpq(667, 1250)
P_kap = fmpq(937, 2000)
P_Nst = 64670000000000
P_X0 = 4 * 10**18
P_cut = 10**4 if SMOKE else 10**8
b = arb(P_b)
lam = arb(P_lam)
kap = arb(P_kap)
Nst = arb(P_Nst)
X0 = arb(P_X0)
n1 = 1 / PI
# Lemma G' compact-box parameters (chosen here; the notes leave them free)
Q1_EXP = 12          # q_1 = 10^12
T1 = 20              # t_1
XSTAR = 20           # x_*
T1Z = 3              # t_1^zeta (rational >= e)
M_CLAMBDA = 10**4 if SMOKE else 10**8    # cut for c_Lambda partial sum (L11)
M_CE = 200           # cut for c_e partial sum (P3c*(6))

params = {"b": "207/50", "lambda": "667/1250", "kappa": "937/2000", "N_star": P_Nst, "X0": P_X0,
          "P": P_cut, "t0": "x^{3/2}", "n1": "1/pi", "variant_zeta": "Bellotti-Wong second estimate (no gamma_1)",
          "g(q)<=sqrt(q)": True, "sigma": "+1", "G": "split (G_D1),(G_zeta)",
          "q1": f"10^{Q1_EXP}", "t1": T1, "x_star": XSTAR, "t1_zeta": T1Z,
          "M_cLambda": M_CLAMBDA, "M_ce": M_CE, "arb_prec_bits": ctx.prec}

M = {}  # metrics
AMB = {}  # alternative readings


# ----------------------------------------------------------------------------------------------
# 1. primes up to P and the arithmetic constants
# ----------------------------------------------------------------------------------------------
def sieve(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n**0.5) + 1, 2):
        if s[i]:
            s[i * i::2 * i] = False
    return np.nonzero(s)[0]


progress("sieve")
log("sieving primes up to 1e8")
primes = sieve(max(P_cut, M_CLAMBDA))
log(f"#primes <= {max(P_cut, M_CLAMBDA)}: {len(primes)}")
PL = [int(p) for p in primes if p <= P_cut]

ctx.prec = 96
progress("Euler products")
c8b_prod = arb(1)
chalf_prod = arb(1)
cT_prod = arb(1)
cg_prod = arb(1)
C2_prod = arb(1)
for i, p in enumerate(PL):
    p1 = p - 1
    c8b_prod *= arb(fmpq(p * p1 + 1, p * p1))
    cT_prod *= arb(fmpq(p * p1 * p1 + 2 * p - 1, p * p1 * p1))
    cg_prod *= arb(fmpq(p * p1 * p1 + 4 * p - 3, p * p1 * p1))
    chalf_prod *= 1 + 1 / (p1 * arb(p).sqrt())
    if p >= 3:
        C2_prod *= arb(fmpq(p1 * p1 - 1, p1 * p1))
    if i % 500000 == 0:
        progress(f"Euler products {i}/{len(PL)}")
ctx.prec = 128
Pc = arb(P_cut)
c8b = Pc / (Pc - 1) * c8b_prod                     # L8(b) / A4(e)
chalf = (2 / (Pc - 1).sqrt()).exp() * chalf_prod   # A4(e)
cT = (2 / (Pc - 1)).exp() * cT_prod
cg = (4 / (Pc - 1)).exp() * cg_prod
C2m = (1 - 1 / Pc) * C2_prod                       # P5(c), first (sharper) inequality
C2m_alt = (1 - 1 / (Pc - 1)) * C2_prod             # P5(c), second inequality (alternative)
log(f"c8b={c8b} chalf={chalf} cT={cT} cg={cg} C2-={C2m}")

# c_Lambda (L11):  sum_{n<=M} Lambda(n) n^{-3/2} + 2(log M+2)/sqrt(M)
progress("c_Lambda")
ctx.prec = 96
cl = arb(0)
Mcl = M_CLAMBDA
for p in primes:
    p = int(p)
    if p > Mcl:
        break
    lp = arb(p).log()
    pk = p
    s = arb(0)
    while pk <= Mcl:
        s += 1 / (arb(pk) * arb(pk).sqrt())
        pk *= p
    cl += lp * s
ctx.prec = 128
cLam = cl + 2 * (arb(Mcl).log() + 2) / arb(Mcl).sqrt()
cL11 = cLam + PI.log() + PI / 2 + A("76/27")
log(f"c_Lambda(upper)={cLam}, c_L11={cL11}")

# c_e (P3c*(6)):  sum_{n<=M} Lambda(n)e^{-n} + e^{-M}(log M + 1/M)
ce = arb(0)
for p in primes:
    p = int(p)
    if p > M_CE:
        break
    pk = p
    while pk <= M_CE:
        ce += arb(p).log() * (-arb(pk)).exp()
        pk *= p
ce_lower = ce
ce = ce + (-arb(M_CE)).exp() * (arb(M_CE).log() + 1 / arb(M_CE))
f1 = amax(arb(1), ce)
log(f"c_e={ce}, f1={f1}")

# c_Theta = sum_{j>=0} e^{-2^j}, tail <= 2 e^{-2^J}
J = 12
cTh = sum(((-arb(2) ** j).exp() for j in range(J)), arb(0)) + 2 * (-arb(2) ** J).exp()
log(f"c_Theta={cTh}")

M.update({"c_8b": c8b, "c_1/2": chalf, "c_T": cT, "c_g": cg, "C2_minus": C2m, "c_Lambda": cLam,
          "c_L11": cL11, "c_e": ce, "f1": f1, "c_Theta": cTh})
AMB["C2_minus_second_ineq_P5c"] = C2m_alt


# ----------------------------------------------------------------------------------------------
# 2. Lemma G' (Rev. 1): n0^{D1}, n0^zeta
# ----------------------------------------------------------------------------------------------
C057 = A("5/7")
c1567 = A("1567/1000")
cE1 = A("22737/100000")


def calE(l):
    return cE1 * l + 2 * (1 + l).log() - A("1/2")


def r1_box(y0, y1, t0, t1):
    """upper bound of r_1 on box log q in [y0,y1], t in [t0,t1].

    N+_q(t) = max(0, P_q(max(t, 5/7))) for every ell (definitions.md Version 1.4, D1_used; Lean NplusD1). The former
    "ell < 1.567 -> box skipped (N+ = 0)" branch was removed on 2026-11-28 (results/Nplus_update/20261128-003312).
    """
    Y = ival(arb(y0), arb(y1))
    q = Y.exp()
    T = ival(arb(t0), arb(t1))
    if t1 <= 5 / 7:
        th = C057
    elif t0 >= 5 / 7:
        th = T
    else:
        th = ival(C057, arb(t1))
    ell = (q * (th + 2) / (2 * PI)).log()
    Pq = th / PI * (q * th / (2 * PI * E)).log() + A("1/4") + calE(ell)
    Pp = pos(Pq)
    Glo = (arb(y0).exp() * (arb(t0) + E)).log()
    num = Pp - arb(t0) / PI * Glo
    return up(pos(num) / Glo)


def r1_point(y, t):
    q = arb(y).exp()
    th = arb(t) if t > 5 / 7 else C057
    ell = (q * (th + 2) / (2 * PI)).log()
    Pq = th / PI * (q * th / (2 * PI * E)).log() + A("1/4") + calE(ell)
    G = (q * (arb(t) + E)).log()
    return pos(pos(Pq) - arb(t) / PI * G) / G


def bb_max_2d(y0, y1, t0, t1, ny=60, nt=40, tol=1e-7, maxit=400000):
    heap = []
    best = arb(0)
    best_pt = None
    ys = np.linspace(y0, y1, ny + 1)
    ts = np.linspace(t0, t1, nt + 1)
    for i in range(ny):
        for j in range(nt):
            u = r1_box(ys[i], ys[i + 1], ts[j], ts[j + 1])
            if u is None:
                continue
            heapq.heappush(heap, (-float(u), ys[i], ys[i + 1], ts[j], ts[j + 1], u))
    it = 0
    while heap:
        negu, a0, a1, c0, c1, u = heapq.heappop(heap)
        ym, tm = 0.5 * (a0 + a1), 0.5 * (c0 + c1)
        v = r1_point(ym, tm)
        if v.lower() > best.lower():
            best, best_pt = v, (ym, tm)
        if float(u) <= float(best.lower()) + tol or it >= maxit:
            heapq.heappush(heap, (negu, a0, a1, c0, c1, u))
            break
        it += 1
        # split the longer side (t scaled by 1)
        if (a1 - a0) >= (c1 - c0):
            parts = [(a0, ym, c0, c1), (ym, a1, c0, c1)]
        else:
            parts = [(a0, a1, c0, tm), (a0, a1, tm, c1)]
        for (p0, p1_, s0, s1) in parts:
            uu = r1_box(p0, p1_, s0, s1)
            if uu is None:
                continue
            heapq.heappush(heap, (-float(uu), p0, p1_, s0, s1, uu))
    ub = max((h[5] for h in heap), key=lambda z: float(z)) if heap else arb(0)
    return ub, best, best_pt, it


progress("n0^{D1} box")
log("branch-and-bound for n0^{K,D1}")
yq1 = float(arb(10) .log() * Q1_EXP)
ub_K, lb_K, pt_K, its = bb_max_2d(math.log(3) - 1e-12, yq1 + 1e-12, 0.0, float(T1))
# make the box upper limit rigorous: we used float endpoints; the last box reaches yq1(+eps) and t1 exactly
log(f"n0^K,D1: upper={ub_K} lower={lb_K} at (log q,t)={pt_K}, iterations={its}")

x1 = arb(10).log() * Q1_EXP + 1  # log(q1 e)
tauII = A("5/7") / PI + cE1 + 2 * (1 + x1).log() / x1


def tauI_first_box(xa, xb):
    X = ival(arb(xa), arb(xb))
    num = pos(calE(X) + A("1/4") - arb(T1) / PI * (2 * PI * E).log())
    return up(num / arb(xa))


# max over x in [1,x*] of first entry of tau_I (rigorous grid; numerator monotone increasing in x)
tI1 = arb(0)
xs = np.linspace(1.0, float(XSTAR), 2001)
for i in range(len(xs) - 1):
    v = tauI_first_box(xs[i], xs[i + 1])
    if v > tI1:
        tI1 = v
tauI = amax(tI1, cE1 + 2 * (1 + arb(XSTAR)).log() / arb(XSTAR))
n0D1 = amax(ub_K, tauI, tauII).upper()   # point upper bound
log(f"tau_I={tauI} (first entry {tI1}), tau_II={tauII}, n0^D1={n0D1}")
lowlim_D1 = A("5/7") / PI + cE1


def Bz(t):
    return t / (2 * PI) * (t / (2 * PI * E)).log() + A("112/1000") * t.log() + A("12567/100000") * t.log().log() + A("377417/100000")


B_e = Bz(E)
twoNz_e = 2 * pos(B_e)


def rz_box(ta, tb):
    T = ival(arb(ta), arb(tb))
    num = pos(2 * pos(Bz(T)) - T / PI * (T + E).log())
    return up(num / (arb(ta) + E).log())


# r^zeta on [e, t1z] by subdivision
rz_max = arb(0)
ts = np.linspace(float(E.upper()) , float(T1Z), 4001)
# exact left end: use E itself for first box
prev = E
for k in range(1, len(ts)):
    T = ival(prev, arb(ts[k]))
    num = pos(2 * pos(Bz(T)) - T / PI * (T + E).log())
    v = up(num / (prev + E).log())
    if v > rz_max:
        rz_max = v
    prev = arb(ts[k])
Rz = lambda t: -t / PI * (2 * PI * E).log() + A("224/1000") * t.log() + A("25134/100000") * t.log().log() + A("754834/100000")
Rz_t1 = pos(Rz(arb(T1Z)))
n0z_enc = amax(twoNz_e, arb(rz_max), Rz_t1)
n0z = n0z_enc  # interval (value = 2N^+_zeta(e) if that entry dominates)
log(f"2N+_zeta(e)={twoNz_e}, max r^zeta on [e,{T1Z}] <= {rz_max}, R_zeta(t1z)^+={Rz_t1}, n0^zeta={n0z}")
n0v = amax(arb(n0D1), n0z)

M.update({"n0K_D1_upper": ub_K, "n0K_D1_lower_attained": lb_K, "tau_I": tauI, "tau_II": tauII, "n0_D1": arb(n0D1),
          "n0_D1_lower_limit_5/(7pi)+0.22737": lowlim_D1, "twoNzeta_plus(e)": twoNz_e, "r_zeta_max_[e,t1z]": arb(rz_max),
          "R_zeta(t1z)^+": Rz_t1, "n0_zeta": n0z, "n0_vee": n0v})
M_extra = {"n0K_D1_argmax_logq_t": pt_K, "n0K_bb_iterations": its}


# ----------------------------------------------------------------------------------------------
# 3. quadratures: z0 = Z^+_zeta(0), J_1(0)
# ----------------------------------------------------------------------------------------------
progress("quadratures")
TQ = 40


def W0(t):
    return SQPI / (PI * t).cosh().sqrt()


# check B > 0 on [e, TQ]
Bmin = None
grid = np.linspace(float(E.upper()), TQ, 4001)
prev = E
for k in range(1, len(grid)):
    T = ival(prev, arb(grid[k]))
    v = Bz(T).lower()
    Bmin = v if Bmin is None or v < Bmin else Bmin
    prev = arb(grid[k])
assert Bmin > 0, "B not positive"
log(f"min B on [e,{TQ}] >= {Bmin}")

PIa = acb(PI)


def integrand_z(t, analytic):
    # (-W_0'(t)) * 2 B(t),  -W_0' = sqrt(pi) (pi/2) sinh(pi t) cosh(pi t)^{-3/2}
    x = PIa * t
    ch = x.cosh()
    mw = acb(SQPI) * (PIa / 2) * x.sinh() * (ch.log(analytic=analytic) * acb(-1.5)).exp()
    lt = t.log(analytic=analytic)
    B = t / (2 * PIa) * (t / (2 * PIa * acb(E))).log(analytic=analytic) + acb(A("112/1000")) * lt \
        + acb(A("12567/100000")) * lt.log(analytic=analytic) + acb(A("377417/100000"))
    return mw * 2 * B


Iz = acb.integral(integrand_z, acb(E), acb(TQ), rel_tol=arb(2) ** -80)
a_ = PI / 2
tailz = SQPI * (PI / 2) * arb(2).sqrt() * (-a_ * TQ).exp() * (arb(TQ) ** 2 / a_ + 2 * arb(TQ) / a_**2 + 2 / a_**3)
z0 = twoNz_e * (W0(arb(0)) - W0(E)) + Iz.real + ival(arb(0), tailz)
# cross-check by integration by parts form: sqrt(pi)*2B(e) + int_e^inf W0 * 2B'
log(f"z0 = Z^+_zeta(0) = {z0}  (integral part {Iz.real}, tail<= {tailz})")
# over-count diagnostic (B-W plateau share of z0 on [0,e]) -- not the gamma_1 variant
M["z0"] = z0
M["z0_plateau_part_[0,e]"] = twoNz_e * (W0(arb(0)) - W0(E))

cL11a = acb(cL11)


def integrand_J(t, analytic):
    num = (t + 2).log(analytic=analytic) + cL11a
    den = (PIa * t).cosh().sqrt(analytic=analytic) * (acb(A("1/4")) + t * t).sqrt(analytic=analytic)
    return num / den


IJ = acb.integral(integrand_J, acb(0), acb(TQ), rel_tol=arb(2) ** -80)
tailJ = arb(2).sqrt() * (2 / PI) * (-PI * TQ / 2).exp()   # (log(t+2)+c)/t <= 1 for t >= 40
J10 = (IJ.real + ival(arb(0), tailJ)) / SQPI
log(f"J_1(0) = {J10}")
d0 = f1 + z0 + 2 * J10
R1 = f1 + z0 + J10
M.update({"J1(0)": J10, "d0": d0, "R1": R1})


# ----------------------------------------------------------------------------------------------
# 4. Lemma U (Rev. 1): a1, a0
# ----------------------------------------------------------------------------------------------
progress("Lemma U")
kapm = kap - 1 / Nst.sqrt()
cbar = 2 * PI * lam / kapm**2


def lemmaU(n0D1_, n0z_):
    cA = SQPI * n0D1_ + S2PI * n1
    cB = SPI2 * n1
    lk = kap.log()
    bA = SQPI * n0D1_ * (1 + lk) + S2PI * (n1 * (lk + (E + 2 / PI).log()) + n1 + n0D1_ / E)
    bB = lambda u: SPI2 * (n1 * (kap * (E + 1 + u)).log() + n1 + n0D1_ / E)
    bAz = SQPI * n0z_ + S2PI * (n1 * (E + 2 / PI).log() + n1 + n0z_ / E)
    bBz = lambda u: SPI2 * (n1 * (kap * (E + 1 + u)).log() + n1 + n0z_ / E)
    phi1 = lambda u: (1 + u * u) ** A("-1/4") * (cA + cB * (1 + u))
    phi0 = lambda u: (1 + u * u) ** A("-1/4") * amax(bAz + (1 + u) * bBz(u), bA + (1 + u) * bB(u))
    # closed form of max phi1
    D1 = (cA + cB) ** 2 - 8 * cB**2
    if D1 > 0:
        um = ((cA + cB) - D1.sqrt()) / (2 * cB)
        assert (um < cbar) or (um > cbar), "u- vs cbar undecided"
        umin = um if um < cbar else cbar
        maxphi1 = amax(phi1(umin), phi1(cbar))
        branch = f"Delta1>0, u-={um}"
    elif D1 <= 0:
        maxphi1 = phi1(cbar)
        branch = "Delta1<=0"
    else:
        raise RuntimeError("Delta1 sign undecided")
    a1 = (kap * lam).sqrt() / 2 * maxphi1
    # max of phi0^+ on [0,cbar]: 1-D branch-and-bound (rigorous upper bound; boxes cover [0, cbar.upper()])
    cb_up = float(cbar.upper())
    us = np.linspace(0.0, cb_up, 2001)
    heap = []
    for i in range(len(us) - 1):
        v = up(pos(phi0(ival(arb(us[i]), arb(us[i + 1])))))
        heapq.heappush(heap, (-float(v), us[i], us[i + 1], v))
    best = arb(0)
    m0pt = None
    for _ in range(200000):
        negv, ua, ub_, v = heapq.heappop(heap)
        um_ = 0.5 * (ua + ub_)
        pv = pos(phi0(arb(um_))).lower()
        for cand, uu in ((pv, um_), (pos(phi0(arb(ub_))).lower() if ub_ <= float(cbar.lower()) else arb(0), ub_)):
            if cand > best:
                best, m0pt = cand, uu
        if float(v) <= float(best) + 1e-11:
            heapq.heappush(heap, (negv, ua, ub_, v))
            break
        for (x0_, x1_) in ((ua, um_), (um_, ub_)):
            vv = up(pos(phi0(ival(arb(x0_), arb(x1_)))))
            heapq.heappush(heap, (-float(vv), x0_, x1_, vv))
    m0 = max((h[3] for h in heap), key=lambda z: float(z))
    # also the exact endpoint value phi0(cbar)
    phi0_cbar = pos(phi0(cbar))
    curve = (1 + cbar**2) ** A("-1/4") * amax(bAz + (1 + cbar) * pos(bBz(cbar)), pos(bA) + (1 + cbar) * pos(bB(cbar)))
    a0 = (kap * lam).sqrt() * amax(arb(m0), curve)
    # which entries/branches are active
    info = {"cA": cA, "cB": cB, "bA": bA, "bB(cbar)": bB(cbar), "bA_zeta": bAz, "bB_zeta(cbar)": bBz(cbar),
            "max_phi1": maxphi1, "phi1(cbar)": phi1(cbar), "max_phi0_plus_upper": arb(m0), "a0_curve_entry": curve,
            "phi0_argmax_u_approx": m0pt, "phi1_branch": branch, "phi0(cbar)^+": phi0_cbar,
            "max_phi0_plus_attained_lower": best,
            "phi0_zeta_branch_at_0": bAz + bBz(arb(0)), "phi0_D1_branch_at_0": bA + bB(arb(0))}
    return a1, a0, info


a1, a0, Uinfo = lemmaU(arb(n0D1), n0z)
log(f"a1={a1} a0={a0}")
rho = a1 / (lam * kap.sqrt() / (2 * kapm))
M.update({"a1": a1, "a0": a0, "rho": rho, "cbar": cbar, "kappa_minus": kapm})
U_extra = {k: (v if not isinstance(v, arb) else v) for k, v in Uinfo.items()}


# ----------------------------------------------------------------------------------------------
# 5. sharp quantities at N (Rev. 2/3 definitions, §9.1 table, §3.4, Lemma Sigma, A8 2R)
# ----------------------------------------------------------------------------------------------
def Jsharp(Aq, Pp):
    return (Aq * (4 + 2 / E + Pp) + Pp**2 / 2 + Pp / E + 2 / E) / (2 * PI).sqrt()


def assemble(N, a1, a0, n0D1_, n0z_, drop_a0=False, i0_unclipped=False, eA1_part2_const=False):
    n0v_ = amax(arb(n0D1_), n0z_)
    L = N.log()
    lmb = L + lam.log()
    Lk = L / 2 + kap.log()
    lm = 1 + lmb
    lnn = 1 + L + (2 * kap**2 / PI).log()
    As = L / 2 + (2 * PI * lam / kapm + 1 / Nst.sqrt()).log()
    Es = L / 2 + (PI * lam / kapm + (E + 1) / Nst.sqrt()).log()
    Ps = L / 2 + (PI * lam / kapm + 1 / Nst.sqrt()).log()
    Ls = L / 2 + ((E + 1) * kap + PI * lam / kapm).log()
    Pas = L / 2 + (2 * PI * lam / kap + 1 / Nst.sqrt()).log()
    ws = 1 / (lam * Nst.sqrt()) + PI / kapm
    Th = Lk / LOG2 * lmb + cTh * Lk
    aJ = arb(3).log() + cL11
    # A6^sp(d), A8 2R
    cA = SQPI * n0D1_ + S2PI * n1
    cZ = SQPI * n0D1_ + 2 * S2PI * n1
    a1n = lambda n: SQPI * n + S2PI * (n1 * (E + 2 / PI).log() + n1 + n / E)
    z1n = lambda n: SQPI * n + 2 * S2PI * (n1 * (E + 2 / PI).log() + n1 + n / E)
    Rs = lambda l: f1 + cZ * l + z1n(n0v_) + Jsharp(l + aJ, arb(0))
    # Lemma Sigma
    sigS = kap.sqrt() * N ** A("1/4") * (Rs(Lk) + lmb + PI / 2 + Th) \
        + N ** A("-1/4") * (kap / lam + 2 * PI / kap).sqrt() * Jsharp(Lk + aJ, Pas) \
        + Th + kap / PI * N.sqrt() * (1 + Lk / LOG2)
    s_sh = a1 + (arb(0) if drop_a0 else a0 / L) + sigS / (N ** A("3/4") * L)
    # P4a'
    eA1 = (lam * N / 2).sqrt() * (4 / E + z0 * (3 * (L + (lam / 2).log()) + 1 / E)) + 2 * arb(2).sqrt() * z0 / E \
        + d0 * (3 * (L + (lam / 2).log()) + 1 / E) + 2 * d0 / E * (2 / (lam * N)).sqrt()         + ((3 + z0 + d0) if eA1_part2_const else (2 + ce))
    a1z = a1n(n0z_)  # A6 at q=1 with n0^zeta
    XZ = 3 * a1z * c8b / PI * (lam * N).sqrt() * (1 + Lk) \
        + 2 * chalf * lam / kapm.sqrt() * N ** A("3/4") * (n1 * Es + n1 + n0z_ / E)
    h1 = R1 + ws.sqrt() * N ** A("-1/4") * Jsharp(aJ, Ps)
    Xh = c8b / PI * As * (1 + Lk) * (Th + h1)
    XTh = c8b / PI * As * kap * N.sqrt() * (lmb + cTh * Lk)
    eI = eA1 + lam * N.sqrt() / (8 * kapm) + 2 * (XZ + Xh + XTh)
    i0 = lam / 2 * ((lam / (2 * kapm)).log() - 2 * EUL - A("1/4")) + c8b * kap**2 / PI**2
    i_sh = lam / 4 + (i0 if i0_unclipped else pos(i0)) / L + eI / (N * L)
    # P4e
    a_sh = cA * Lk + a1n(n0v_)
    l_sh = n1 * Ls + n1 + n0v_ / E
    JZ = 2 * lam**2 * N**2 / PI * c8b * (1 + Lk) * (a_sh + SQPI * l_sh * As.sqrt()) ** 2
    hQ = Rs(Lk) + lmb + PI / 2 + ws.sqrt() * N ** A("-1/4") * Jsharp(Lk + aJ, Ps) + 2 * Th
    JH = lam * N / 2 * c8b * (1 + Lk) * hQ**2
    j_sh = 2 * (JZ.sqrt() + JH.sqrt()) / (N ** A("5/4") * L ** A("3/2"))
    # P4b
    B1 = 4 * cT**2 * cg / (kapm**2 * N) * (lam * N) ** 3 * (lm**3 / E**2 + A("15/8") * lm**2 * (lm + 3))
    B2 = 2 * cT**2 * cg * kap**4 * N**2 / PI**5 * (14 * lnn**3 + 12 * lnn**2 + 24 * lnn + 24)
    b_sh = (B1.sqrt() + B2.sqrt()) / (N ** A("5/4") * L ** A("3/2"))
    K = (s_sh * i_sh.sqrt() + j_sh + b_sh) ** 2
    nrm = N ** A("5/2") * L**3
    forms = {"B1_L": L, "B2_L+log(lam/2)": L + (lam / 2).log(), "B3_ell_lam": lmb, "B4_L_kap": Lk, "B5_ell_m": lm,
             "B6_ell_n": lnn, "B7_A": As, "B8_E": Es, "B9_P": Ps, "B10_Lsharp": Ls, "B11_Pa": Pas}
    return {"L": L, "sigma_S": sigS, "s_sharp": s_sh, "eps_A1": eA1, "X_Z": XZ, "h1_sharp": h1, "X_h": Xh, "X_Theta": XTh,
            "eps_I": eI, "i0": i0, "i_sharp": i_sh, "a_sharp": a_sh, "l_sharp": l_sh, "J_Z": JZ, "h_Q": hQ, "J_H": JH,
            "j_sharp": j_sh, "B_1": B1, "B_2": B2, "b_sharp": b_sh, "K": K, "cA": cA, "cZ": cZ,
            "a1_zeta(=A6 q=1)": a1z, "w_star": ws, "Theta_sharp": Th, "R_sharp(L_kap)": Rs(Lk), "a_J": aJ,
            "JZ_norm": JZ / nrm, "JH_norm": JH / nrm, "B1_norm": B1 / nrm, "B2_norm": B2 / nrm, "forms": forms}


progress("assemble")
S = assemble(Nst, a1, a0, arb(n0D1), n0z)
Kp = S["K"]

# ----------------------------------------------------------------------------------------------
# 6. C
# ----------------------------------------------------------------------------------------------
def gP6(x):
    return 2 * arb(4).log() * x.sqrt() * x.log() + 4 * x ** A("1/3") * x.log() ** 2


def assemble_C(Kp_, C2m_):
    F1 = 1 / (1 - b ** A("-1/2"))
    F2 = 1 / C2m_**2
    m1 = 4 / b**2 * (-2 / (b * lam)).exp()
    m2 = 4 * (-2 / lam).exp()
    mb = m1 if m1 < m2 else (m2 if m2 < m1 else None)
    if mb is None:
        raise RuntimeError("m_b undecided")
    F3 = 1 / mb
    eta = gP6(Nst) / (2 * C2m_ * Nst)
    tail = Nst / (2 * X0.sqrt() * X0.log() ** 3)
    lead = F1 * F2 / (1 - eta) ** 2 * F3 * Kp_
    return {"F1": F1, "F2": F2, "F3": F3, "m_b": mb, "m_b_entry": "4/b^2 e^{-2/(b lam)}" if m1 < m2 else "4 e^{-2/lam}",
            "eta_star": eta, "(1-eta)^-2": 1 / (1 - eta) ** 2, "lead_term": lead, "tail_term": tail, "C": lead + tail}


CC = assemble_C(Kp, C2m)
C = CC["C"]
log(f"K+* = {Kp}")
log(f"C = {C}")

M.update({"L_star": S["L"], "sigma_S_sharp(N*)": S["sigma_S"], "s_sharp": S["s_sharp"], "i_sharp": S["i_sharp"],
          "j_sharp": S["j_sharp"], "b_sharp": S["b_sharp"], "K_plus_star": Kp,
          "eps_A1_sharp": S["eps_A1"], "X_Z_sharp": S["X_Z"], "h1_sharp": S["h1_sharp"], "X_h_sharp": S["X_h"],
          "X_Theta_sharp": S["X_Theta"], "eps_I_sharp": S["eps_I"], "i0": S["i0"], "a_frak_sharp": S["a_sharp"],
          "l_frak_sharp": S["l_sharp"], "J_Z_sharp": S["J_Z"], "h_Q_sharp": S["h_Q"], "J_H_sharp": S["J_H"],
          "B_1_sharp": S["B_1"], "B_2_sharp": S["B_2"], "c_A": S["cA"], "c_Z": S["cZ"], "a_frak_1(n0zeta)": S["a1_zeta(=A6 q=1)"],
          "w_star": S["w_star"], "Theta_sharp(N*)": S["Theta_sharp"], "R_sharp(L_kappa)": S["R_sharp(L_kap)"], "a_J": S["a_J"],
          "a0_over_L": a0 / S["L"], "sigma_over_N34L": S["sigma_S"] / (Nst ** A("3/4") * S["L"])})
for k in ("F1", "F2", "F3", "m_b", "eta_star", "(1-eta)^-2", "lead_term", "tail_term", "C"):
    M[k] = CC[k]
M["nonvacuity_C*X0^0.5*logX0^3 / (X0/2)"] = C * X0.sqrt() * X0.log() ** 3 / (X0 / 2)
for k in ("cA", "cB", "bA", "bB(cbar)", "bA_zeta", "bB_zeta(cbar)", "max_phi1", "phi1(cbar)", "max_phi0_plus_upper",
          "a0_curve_entry", "phi0_zeta_branch_at_0", "phi0_D1_branch_at_0", "phi0(cbar)^+", "max_phi0_plus_attained_lower"):
    M["U_" + k] = Uinfo[k]

# ----------------------------------------------------------------------------------------------
# 7. diagnostics and alternative readings
# ----------------------------------------------------------------------------------------------
progress("diagnostics")
# (a) share of a0/L (4d-15(a))
Sa0 = assemble(Nst, a1, a0, arb(n0D1), n0z, drop_a0=True)
M["diag_K_without_a0"] = Sa0["K"]
M["diag_share_a0_in_K"] = 1 - Sa0["K"] / Kp
# (b) n0^zeta -> n0^D1 everywhere (4d-15(b)); diagnostic, not a bound
a1b, a0b, _ = lemmaU(arb(n0D1), arb(n0D1))
Sz = assemble(Nst, a1b, a0b, arb(n0D1), arb(n0D1))
M["diag_K_zeta_replaced"] = Sz["K"]
M["diag_share_zeta_in_K"] = 1 - Sz["K"] / Kp
M["diag_C_zeta_replaced"] = assemble_C(Sz["K"], C2m)["C"]
# (c) alternative C2^- (second inequality of P5(c))
AMB["C_with_C2minus_second_ineq"] = assemble_C(Kp, C2m_alt)["C"]
# (c2) reading: i0 instead of i0^+ in i_sharp (NOT a valid bound under (E*); notes say i0^+)
AMB["C_with_i0_unclipped_DIAGNOSTIC"] = assemble_C(assemble(Nst, a1, a0, arb(n0D1), n0z, i0_unclipped=True)["K"], C2m)["C"]
# (c3) reading: part-2 constant 3+D1+D0 in eps_A1 instead of part-3 [CORR] 2+c_e (superseded; still a valid bound)
AMB["C_with_eA1_part2_constant_3+z0+d0"] = assemble_C(assemble(Nst, a1, a0, arb(n0D1), n0z, eA1_part2_const=True)["K"], C2m)["C"]
# (d) sensitivity to n0^{D1}: use the attained lower value instead of the certified upper bound
n0l = amax(lb_K.lower(), tauI.upper(), tauII.upper()).upper()
a1l, a0l, _ = lemmaU(n0l, n0z)
M["diag_n0D1_attained_lower"] = arb(n0l)
Sl = assemble(Nst, a1l, a0l, n0l, n0z)
M["diag_C_at_n0D1_attained_lower"] = assemble_C(Sl["K"], C2m)["C"]
# (e) shares of terms in K
s, i_, j, bb = S["s_sharp"], S["i_sharp"], S["j_sharp"], S["b_sharp"]
lead_lim = a1 * (lam / 4).sqrt()
M["diag_limit_Nstar_to_inf_K=a1^2*lam/4"] = lead_lim**2
M["diag_ratio_K_over_limit"] = Kp / lead_lim**2
# (f) (E*) monotonicity, NON-RIGOROUS sampling check on N in [N*, N* e^{60}]
mono = {}
names = ["s_sharp", "i_sharp", "JZ_norm", "JH_norm", "B1_norm", "B2_norm"]
prev_vals = None
ok = {n: True for n in names}
for kk in range(0, 241):
    Nn = Nst * (arb(kk) / 4).exp()
    Sn = assemble(Nn, a1, a0, arb(n0D1), n0z)
    vals = {n: fl(Sn[n]) for n in names}
    if prev_vals:
        for n in names:
            if vals[n] > prev_vals[n] * (1 + 1e-14):
                ok[n] = False
    prev_vals = vals
mono = {n: ("nonincreasing on sample" if ok[n] else "INCREASES somewhere on sample") for n in names}
forms_pos = {k: bool(v > 0) for k, v in S["forms"].items()}

# ----------------------------------------------------------------------------------------------
# 8. write outputs
# ----------------------------------------------------------------------------------------------
out = {"run": STAMP, "description": "Independent recomputation of Theorem A constant C from lemma notes only",
       "parameters": params,
       "metrics": {k: jd(v) for k, v in M.items()},
       "alternative_readings": {k: jd(v) for k, v in AMB.items()},
       "extra": {"n0K_D1_argmax_logq_t": M_extra["n0K_D1_argmax_logq_t"],
                 "n0K_bb_iterations": M_extra["n0K_bb_iterations"],
                 "lemmaU_phi1_branch": Uinfo["phi1_branch"], "lemmaU_phi0_argmax_u_approx": Uinfo["phi0_argmax_u_approx"],
                 "m_b_active_entry": CC["m_b_entry"],
                 "Estar_ii_sampling_check_NONRIGOROUS": mono,
                 "Estar_i_base_forms_positive_at_Lstar": forms_pos,
                 "base_forms_at_Lstar": {k: jd(v) for k, v in S["forms"].items()}},
       "rigorous_upper_bound_C": math.nextafter(float(C.upper()), math.inf)}
with open(os.path.join(OUTDIR, "metrics.json"), "w", encoding="utf-8") as f:
    json.dump(out, f, indent=1, ensure_ascii=False)
with open(os.path.join(OUTDIR, "command.txt"), "w", encoding="utf-8") as f:
    f.write(f"{sys.executable} -B {os.path.abspath(__file__)}\n")
with open(os.path.join(OUTDIR, "env.txt"), "w", encoding="utf-8") as f:
    f.write(f"python {sys.version}\nplatform {platform.platform()}\npython-flint {flint.__version__}\n"
            f"numpy {np.__version__}\narb prec {ctx.prec}\n")
log(f"wrote {OUTDIR}")
progress(f"done C={C}")
LOGF.close()
