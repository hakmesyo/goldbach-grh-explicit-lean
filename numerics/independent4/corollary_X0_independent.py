"""Constant for all X >= 4, recomputed at the block size N = X_0 by a separate program.

Two variants of the bound E(X) <= C_cor X^(1/2) (log X)^3 for every X >= 4, both under GRH and with the verification of the
binary Goldbach conjecture up to X_0 = 4*10^18 (no exception in [4, X_0]):

  V1: blocks N_j = X b^(-j) down to X_0 only.  The quantity F(N) = Delta#(N) sqrt(I#(N)) + J#(N) + V#(N), with the positive part
      of i_0 in I#, is nonincreasing on [N_*, oo), so F(N) <= F(X_0) for N >= X_0.  The prime-power bound is used with
      eta(X_0) = Pi^+(X_0) / (2 C_2^- X_0).
        C_cor^V1 = F(X_0)^2 / [(1 - b^(-1/2)) (C_2^-)^2 (1 - eta(X_0))^2 m_b(lambda)].
  V2: as V1, but the L^2 bound keeps i_0 with its sign:  I'(N) = lambda/4 + i_0/L + eps_I#(N)/(N L).
        i_1 = i_0 + eps_I#(X_0)/X_0,  d = a_0 + sigma#(X_0)/X_0^(3/4),  u_0 = 1/log X_0,
        h(u) = d lambda/2 + a_1 i_1 + 3 d i_1 u.
      Conditions: i_1 < 0; lambda/4 + i_1 u_0 > 0; h(0) > 0; h(u_0) > 0; every monomial of the expansions of eps_I#(N)/N and
      sigma#(N)/N^(3/4) has a positive margin a - sum_{b_j>0} b_j/(L_* + xi_j).  Then g(u) = (a_1 + d u) sqrt(lambda/4 + i_1 u)
      is increasing on (0, u_0], and
        C_cor^V2 = [Delta#(X_0) sqrt(I'(X_0)) + J#(X_0) + V#(X_0)]^2 / [same denominator].

All definitions that contain N_* (kappa_-, U_j#, w_*, i_0) are kept; only the point of evaluation is N = X_0.
The program also evaluates the constant of the theorem and the constant for all X >= 4 at N = N_* as a check.
These constants use the numerical verification of the binary Goldbach conjecture up to X_0 = 4*10^18 (Oliveira e Silva,
Herzog and Pardi, 2014). They are computed here and are not proved in Lean; the Lean development proves the theorem and the
corollary with the constant 3.11.

The computing functions (auxiliary constants, a_1 and a_0, the sharp quantities, the 30 forms and 46 monomials) are those of
C_from_article.py in this folder, which was written from the text of the article alone; the program does not import it and
does not use the other programs of this repository.  Changes: one process for the prime products, no comparison with stored
records, and the evaluation at N = X_0 with its conditions.  The comparison with numerics/corollary_X0.py is described in
logs/corollary_X0/NOTE.md.

All real quantities are balls (python-flint / Arb, outward rounding, 200 bits).  Upper bounds are reported as the upper end of
the enclosure rounded upward, and lower bounds as the lower end rounded downward.

Run from the repository root (one process at low priority, about one minute):
  python -B numerics/independent4/corollary_X0_independent.py --out out/corollary_X0_independent --seed 20261231
Quick test (smaller cuts, values not meant for use):
  python -B numerics/independent4/corollary_X0_independent.py --smoke --out out/corollary_X0_independent_smoke --seed 20261231
"""
import argparse
import hashlib
import heapq
import json
import math
import os
import platform
import random
import re
import sys
import time
from datetime import datetime, timedelta

from flint import arb, acb, fmpq, fmpz, ctx

PREC = 200
DGP_LOWER = "11073.4445"     # lower bound for the constant of the other development used for the ratio (decimal, exact rational)


# ----------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------
def Q(p, q=1):
    return fmpq(p, q)


def dec(s):
    """exact rational value of a decimal string, e.g. '1.0206e-5'"""
    s = s.replace("\\,", "").replace(" ", "")
    m = re.fullmatch(r"([+-]?)(\d*)(?:\.(\d*))?(?:e([+-]?\d+))?", s)
    if not m:
        raise ValueError(s)
    sg, ip, fp, ex = m.groups()
    fp = fp or ""
    v = fmpq(int((ip or "0") + fp), 1)
    e = int(ex or 0) - len(fp)
    v = v * fmpq(10) ** e if e >= 0 else v / fmpq(10) ** (-e)
    return -v if sg == "-" else v


def ulp(s):
    m = re.fullmatch(r"[+-]?\d*(?:\.(\d*))?(?:e([+-]?\d+))?", s.replace("\\,", "").replace(" ", ""))
    e = int(m.group(2) or 0) - len(m.group(1) or "")
    return fmpq(10) ** e if e >= 0 else 1 / fmpq(10) ** (-e)


def A(x):
    return x if isinstance(x, arb) else arb(x)


def up(x):
    return A(x).upper()


def lo(x):
    return A(x).lower()


def hull(a, b):
    return A(a).union(A(b))


def pos(x):
    """enclosure of max(x,0)"""
    x = A(x)
    if x.lower() >= 0:
        return x
    if x.upper() <= 0:
        return arb(0)
    return arb(0).union(x.upper())


def amax(*xs):
    r = A(xs[0])
    for x in xs[1:]:
        r = r.max(A(x))
    return r


def fl(x):
    return float(A(x).mid())


def st(x, n=20):
    return A(x).str(n, radius=True)


def ser(x):
    """exact serialization of the two endpoints of a ball"""
    m1, e1 = x.lower().man_exp()
    m2, e2 = x.upper().man_exp()
    return (int(m1), int(e1), int(m2), int(e2))


def unser(t):
    m1, e1, m2, e2 = t

    def one(m, e):
        r = fmpq(m) * fmpq(2) ** e if e >= 0 else fmpq(m) / fmpq(2) ** (-e)
        return arb(r)

    return one(m1, e1).union(one(m2, e2))


# ----------------------------------------------------------------------------------------------
# primes: Euler products, C_2 and c_Lambda
# ----------------------------------------------------------------------------------------------
def sieve_small(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(2, n + 1) if s[i]]


def seg_primes(a, b, base):
    """primes in (a,b]"""
    n = b - a
    s = bytearray([1]) * n  # s[i] <-> a+1+i
    for p in base:
        if p * p > b:
            break
        start = max(p * p, ((a + p) // p) * p)
        s[start - a - 1:: p] = bytearray(len(range(start - a - 1, n, p)))
    return [a + 1 + i for i in range(n) if s[i] and a + 1 + i >= 2]


def prime_chunk(job):
    a, b, M, prec = job
    ctx.prec = prec
    base = sieve_small(int(math.isqrt(b)) + 1)
    p1 = arb(1); p2 = arb(1); p3 = arb(1); p4 = arb(1); tw = arb(1); sL = arb(0)
    cnt = 0
    for p in seg_primes(a, b, base):
        cnt += 1
        P = arb(p)
        sq = P.sqrt()
        pm = p - 1
        p1 *= 1 + 1 / arb(p * pm)                              # c_1
        p2 *= 1 + 1 / (pm * sq)                                # c_2
        p3 *= 1 + arb(2 * p - 1) / arb(p * pm * pm)            # c_3
        p4 *= 1 + arb(4 * p - 3) / arb(p * pm * pm)            # c_4
        if p >= 3:
            tw *= 1 - 1 / arb(pm * pm)                         # C_2
        lp = P.log()
        t = 1 / (P * sq)                                       # p^(-3/2)
        s = arb(0); pw = arb(1); n = p
        while n <= M:                                          # n = p^k <= M
            pw *= t
            s += pw
            n *= p
        sL += lp * s
    return (a, b, cnt, [ser(x) for x in (p1, p2, p3, p4, tw, sL)])


def prime_constants(cut_small, cut, workers, progress):
    """partial products and partial sum of c_Lambda at cut_small and at cut (one process; 'workers' is ignored)"""
    out = {}
    # small cut (own c_Lambda cut, only used for information)
    r = prime_chunk((0, cut_small, cut_small, PREC))
    out[cut_small] = [unser(x) for x in r[3]] + [r[2]]
    step = 10 ** 6
    jobs = []
    a = 0
    while a < cut:
        b = min(cut, a + step)
        jobs.append((a, b, cut, PREC))
        a = b
    acc = [arb(1)] * 5 + [arb(0)]
    cnt = 0
    done = 0
    for job in jobs:
        r = prime_chunk(job)
        ctx.prec = PREC
        v = [unser(x) for x in r[3]]
        for i in range(5):
            acc[i] = acc[i] * v[i]
        acc[5] = acc[5] + v[5]
        cnt += r[2]
        done += 1
        progress("prime products (one process)", done, len(jobs))
    out[cut] = acc + [cnt]
    return out


def bounds_from_products(pr, P, Mlam):
    """Lemma eulercut, eq. C2minus, eq. cLambda: rigorous (upper) bounds, plus trivial other-side bounds"""
    p1, p2, p3, p4, tw, sL, _ = pr
    PP = arb(P)
    r = {}
    r["c1"] = PP / (PP - 1) * p1
    r["c2"] = (2 / (PP - 1).sqrt()).exp() * p2
    r["c3"] = (2 / (PP - 1)).exp() * p3
    r["c4"] = (4 / (PP - 1)).exp() * p4
    r["C2m"] = (1 - 1 / PP) * tw
    r["cLam"] = sL + 2 * (arb(Mlam).log() + 2) / arb(Mlam).sqrt()
    r["other_side"] = dict(c1=p1, c2=p2, c3=p3, c4=p4, C2m=tw, cLam=sL)
    return r


def c_theta():
    """c_Theta = sum_{j>=0} exp(-2^j), partial sum and geometric tail"""
    J = 10
    s = arb(0)
    for j in range(J):
        s += (-arb(2 ** j)).exp()
    x = (-arb(2 ** J)).exp()
    return hull(s, s + x / (1 - x))


def c_e(M=200):
    """Lemma P3cstar(4)"""
    s = arb(0)
    for p in sieve_small(M):
        lp = arb(p).log()
        n = p
        while n <= M:
            s += lp * (-arb(n)).exp()
            n *= p
    return hull(s, s + (-arb(M)).exp() * (arb(M).log() + 1 / arb(M)))


# ----------------------------------------------------------------------------------------------
# dual numbers (value, derivative) in ball arithmetic
# ----------------------------------------------------------------------------------------------
class D1:
    __slots__ = ("v", "d")

    def __init__(self, v, d=0):
        self.v = A(v)
        self.d = A(d)

    @staticmethod
    def lift(x):
        return x if isinstance(x, D1) else D1(x, 0)

    def __add__(self, o):
        o = D1.lift(o)
        return D1(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return D1(-self.v, -self.d)

    def __sub__(self, o):
        return self + (-D1.lift(o))

    def __rsub__(self, o):
        return D1.lift(o) + (-self)

    def __mul__(self, o):
        o = D1.lift(o)
        return D1(self.v * o.v, self.v * o.d + self.d * o.v)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = D1.lift(o)
        return D1(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))

    def log(self):
        return D1(self.v.log(), self.d / self.v)

    def exp(self):
        e = self.v.exp()
        return D1(e, e * self.d)


def Log(x):
    return x.log() if isinstance(x, D1) else A(x).log()


def Exp(x):
    return x.exp() if isinstance(x, D1) else A(x).exp()


def sq(x):
    """tight enclosure of x^2 (a plain ball product of a wide ball may reach below 0)"""
    if isinstance(x, D1):
        return D1(sq(x.v), 2 * x.v * x.d)
    x = A(x)
    l, h = x.abs_lower(), x.abs_upper()
    return hull(l * l, h * h)


def w14(u):
    """(1+u^2)^(-1/4)"""
    return Exp(Log(1 + sq(u)) * arb(Q(-1, 4)))


def sup_1d(F, a, b, tol=1e-15, maxbox=200000):
    """rigorous enclosure of max_{[a,b]} F by branch and bound; F takes D1.
    returns (upper, lower, argmax box, number of boxes, all-boxes-monotone flag)"""
    a = A(a).lower(); b = A(b).upper()

    def bound(l, r):
        X = l.union(r)
        m = X.mid()
        FX = F(D1(X, 1))
        Fm = F(D1(m, 0)).v
        rad = (X - m).abs_upper()
        ub = FX.v.upper() if FX.v.is_finite() else arb.pos_inf()
        if FX.d.is_finite():
            t = (Fm + rad * FX.d.abs_upper()).upper()
            if t < ub:
                ub = t
        lb = Fm.lower()
        if FX.d > 0:
            e = F(D1(r, 0)).v
            ub = e.upper() if e.upper() < ub else ub
            lb = e.lower() if e.lower() > lb else lb
        elif FX.d < 0:
            e = F(D1(l, 0)).v
            ub = e.upper() if e.upper() < ub else ub
            lb = e.lower() if e.lower() > lb else lb
        return ub, lb

    u0, l0 = bound(a, b)
    heap = [(-float(u0), 0, a, b, u0)]
    best = l0
    k = 1
    while k < maxbox:
        _, _, l, r, ub = heapq.heappop(heap)
        if (ub - best).upper() < tol:
            heapq.heappush(heap, (-float(ub), k + 1, l, r, ub))
            break
        m = ((l + r) / 2).mid()
        for (x, y) in ((l, m), (m, r)):
            ub, lb = bound(x, y)
            if lb > best:
                best = lb
            if ub < best:
                continue
            k += 1
            heapq.heappush(heap, (-float(ub), k, x, y, ub))
    top = max(heap, key=lambda h: float(h[4]))
    U = heap[0][4]
    for h in heap:
        if h[4] > U:
            U = h[4]
    return U, best, (float(top[2]), float(top[3])), k


# ----------------------------------------------------------------------------------------------
# the integrals Phi^+_zeta(0) and Upsilon^+_1(0)
# ----------------------------------------------------------------------------------------------
def two_Nzeta(t):
    """2 N_zeta^+(t) for t>=e (real or complex, without the max, which is inactive: see check)"""
    if isinstance(t, acb):
        lt = t.log(); llt = lt.log()
        pi = acb.pi(); e = acb(arb.const_e())
    else:
        lt = t.log(); llt = lt.log()
        pi = arb.pi(); e = arb.const_e()
    return 2 * (t / (2 * pi) * (lt - (2 * pi * e).log()) + arb(dec("0.11200")) * lt
                + arb(dec("0.12567")) * llt + arb(dec("3.77417")))


def exp_moments(T, s):
    """int_T^inf t^k e^{-s t} dt, k=0,1,2"""
    e = (-s * T).exp()
    return e / s, e * (T / s + 1 / s ** 2), e * (T * T / s + 2 * T / s ** 2 + 2 / s ** 3)


def integrals(cL, n, T=40):
    pi = arb.pi(); E = arb.const_e()
    out = {}
    s = pi / 2
    # W_0(t) = sqrt(pi) (cosh pi t)^(-1/2);  int_0^e -W_0' = sqrt(pi) - W_0(e)
    N0 = 2 * pos(3 * arb(0) + (E / (2 * pi) * (E / (2 * pi * E)).log() + arb(dec("0.11200")) + arb(dec("3.77417"))))
    out["2Nz(e)"] = N0
    head = (pi.sqrt() - pi.sqrt() * ((pi * E).cosh()) ** arb(Q(-1, 2))) * N0
    # tail: 2N <= t^2/(2 pi^2 e) + 0.47534 t + 7.54834 for t >= 40
    # ( (t/pi) log(t/(2 pi e)) <= t^2/(2 pi^2 e), log t <= t, log log t <= t )
    m0, m1, m2 = exp_moments(arb(T), s)
    tail_phi = arb(2) ** arb(Q(-1, 2)) * pi * pi.sqrt() * (m2 / (2 * pi ** 2 * E) + arb(dec("0.47534")) * m1
                                                          + arb(dec("7.54834")) * m0)
    # tail of Upsilon: log(t+2) <= t+1, (1/4+t^2)^(-1/2) <= 1/T
    tail_ups = 1 / pi.sqrt() * arb(2).sqrt() * (m1 + (1 + cL) * m0) / T
    out["tail_phi"] = tail_phi; out["tail_ups"] = tail_ups

    # (a) tight enclosures by Arb's rigorous quadrature
    def f_phi(z, an):
        c = (acb.pi() * z)
        ch = c.cosh()
        return acb(pi * pi.sqrt() / 2) * c.sinh() / (ch * ch.sqrt(analytic=an)) * _tN(z, an)

    def _tN(z, an):
        lt = z.log(analytic=an); llt = lt.log(analytic=an)
        return 2 * (z / (2 * pi) * (lt - (2 * pi * E).log()) + arb(dec("0.11200")) * lt
                    + arb(dec("0.12567")) * llt + arb(dec("3.77417")))

    def f_ups(z, an):
        ch = (acb.pi() * z).cosh()
        return ((z + 2).log(analytic=an) + cL) / (ch.sqrt(analytic=an) * (z * z + arb(Q(1, 4))).sqrt(analytic=an))

    I1 = acb.integral(f_phi, acb(E), acb(14)).real + acb.integral(f_phi, acb(14), acb(T)).real
    out["Phi_tight"] = hull(head + I1, head + I1 + tail_phi)
    J = arb(0)
    for x, y in ((0, 1), (1, 5), (5, T)):
        J += acb.integral(f_ups, acb(x), acb(y)).real
    J = J / pi.sqrt()
    out["Ups_tight"] = hull(J, J + tail_ups)

    # (b) interval Riemann sums as described in the article (n boxes, T=40, break at 14)
    n1 = int(fmpz(int(((14 - E) / (T - E) * n).mid().floor().unique_fmpz())))
    n2 = n - n1
    out["riemann_split"] = (n1, n2)

    def riemann(F, x0, x1, m):
        h = (x1 - x0) / m
        s_ = arb(0)
        l = x0
        for i in range(m):
            r = x0 + h * (i + 1)
            s_ += F(l.union(r))
            l = r
        return s_ * h

    def g_phi(t):
        c = pi * t
        ch = c.cosh()
        return c.sinh() / (ch * ch.sqrt()) * pos(two_Nzeta(t))

    def g_ups(t):
        return ((t + 2).log() + cL) / ((pi * t).cosh().sqrt() * (t * t + arb(Q(1, 4))).sqrt())

    # the same sums with another interval form of the same integrands (information on the spread only)
    def g_phi2(t):
        c = pi * t
        return c.tanh() / c.cosh().sqrt() * pos(two_Nzeta(t))

    def g_ups2(t):
        return ((t + 2).log() + cL) / ((pi * t).cosh() * (sq(t) + arb(Q(1, 4)))).sqrt()

    R = pi * pi.sqrt() / 2 * (riemann(g_phi2, E, arb(14), n1) + riemann(g_phi2, arb(14), arb(T), n2))
    out["Phi_riemann_form2"] = hull(head + R, head + R + tail_phi)
    R = riemann(g_ups2, arb(0), arb(T), n) / pi.sqrt()
    out["Ups_riemann_form2"] = hull(R, R + tail_ups)
    R = pi * pi.sqrt() / 2 * (riemann(g_phi, E, arb(14), n1) + riemann(g_phi, arb(14), arb(T), n2))
    out["Phi_riemann"] = hull(head + R, head + R + tail_phi)
    R = riemann(g_ups, arb(0), arb(T), n) / pi.sqrt()
    out["Ups_riemann"] = hull(R, R + tail_ups)
    return out


# ----------------------------------------------------------------------------------------------
# parameters and derived quantities
# ----------------------------------------------------------------------------------------------
class Par:
    def __init__(self, b=Q(207, 50), lam=Q(667, 1250), kap=Q(3773, 10000), Ns=Q(64670000000000),
                 X0=Q(4 * 10 ** 18), nL=Q(372453, 500000), nz=Q(3091053, 500000), t1=Q(1, 100000)):
        self.b, self.lam, self.kap, self.Ns, self.X0 = b, lam, kap, Ns, X0
        self.nL, self.nz, self.t1 = nL, nz, t1

    def but(self, **kw):
        d = dict(b=self.b, lam=self.lam, kap=self.kap, Ns=self.Ns, X0=self.X0, nL=self.nL, nz=self.nz, t1=self.t1)
        d.update(kw)
        return Par(**d)


class Der:
    """derived quantities (zero counts, arcs) for given parameters"""

    def __init__(self, P):
        pi = arb.pi(); E = arb.const_e()
        self.pi, self.E = pi, E
        self.P = P
        self.b, self.lam, self.kap, self.Ns, self.X0 = map(arb, (P.b, P.lam, P.kap, P.Ns, P.X0))
        self.nL, self.nz = arb(P.nL), arb(P.nz)
        self.n1 = 1 / pi
        self.Ls = self.Ns.log()
        self.km = self.kap - 1 / self.Ns.sqrt()
        s2p = (2 / pi).sqrt(); sp2 = (pi / 2).sqrt(); sp = pi.sqrt()
        self.s2p, self.sp2, self.sp = s2p, sp2, sp
        self.cA = sp * self.nL + s2p * self.n1
        self.cA0 = sp * self.nL + 2 * s2p * self.n1
        self.cB = sp2 * self.n1
        self.cbar = 2 * pi * self.lam / self.km ** 2
        self.kl = (self.kap * self.lam).sqrt()

    def Xi(self, n, s):                       # Xi_{1,n}(s)
        return s * (self.n1 * (self.E + s).log() + self.n1 + n / self.E)

    def A1(self, n):                          # A_{1,n}
        return self.sp * n + self.sp2 * self.Xi(n, 2 / self.pi)

    def A01(self, n):                         # A^0_{1,n}
        return self.sp * n + 2 * self.sp2 * self.Xi(n, 2 / self.pi)

    def An1(self, n):                         # A^natural_{1,n}
        s = 2 / self.pi
        x = s * (self.n1 * (self.E + s).log() + self.n1) + n * (1 + s / self.E).log()
        return self.sp * n + self.sp2 * x

    def Bn1(self, u):                         # B^natural_1(u)
        return self.n1 * Log(self.E + 1 + u) + self.n1

    def D(self, n, u):                        # D_n(u)
        return self.sp2 * n * Log(1 + (1 + u) / self.E)

    def pA(self, t):
        lt = (t * self.kap).log()
        return (self.sp * self.nL * (1 + lt)
                + self.s2p * (self.n1 * (lt + (self.E + 2 / self.pi).log()) + self.n1)
                + self.sp2 * self.nL * (1 + 2 / (self.pi * self.E)).log())

    def pB(self, t, u):
        return self.sp2 * (self.n1 * Log(t * self.kap * (self.E + 1 + u)) + self.n1)

    def psi(self, u):
        return self.cA + self.cB * (1 + u)

    def Uz(self, u):
        return self.An1(self.nz) + self.sp2 * (1 + u) * self.Bn1(u) + self.D(self.nz, u)

    def xL(self, t, u):
        return self.pA(t) + (1 + u) * self.pB(t, u) + self.D(self.nL, u)

    def psi1(self, u):
        return w14(u) * self.psi(u)

    def br1(self, u):                         # first branch of psi_0
        return w14(u) * (self.Uz(u) - self.Ls / 2 * self.psi(u))

    def br2(self, u):                         # second branch of psi_0
        return w14(u) * self.xL(arb(1), u)

    def g0(self, t):
        return t * (t * t + self.cbar ** 2) ** arb(Q(-1, 4))

    def g1(self, t):
        return (t + self.cbar) * (t * t + self.cbar ** 2) ** arb(Q(-1, 4))

    def k(self, t):
        return (self.E + 1 + self.cbar / t).log() + 1 - self.Ls / 2

    def curve(self):
        o = arb(1); t1 = arb(self.P.t1); c = self.cbar
        EL = self.g0(o) * ((1 + c) * pos(self.pB(o, c)) + pos(self.pA(o)) + self.D(self.nL, c))
        x = pos(self.An1(self.nz) - self.Ls / 2 * self.cA)
        Elo = self.g0(t1) * x + self.g0(t1) * self.D(self.nz, c / t1) + self.g1(t1) * pos(self.pB(t1, c / t1))
        Ehi = self.g0(o) * x + self.g0(o) * self.D(self.nz, c) + self.g1(o) * self.cB * pos(self.k(t1))
        return EL, Elo, Ehi

    def a1a0(self):
        r = {}
        U, Lb, box, k = sup_1d(self.psi1, arb(0), self.cbar)
        r["max_psi1"] = hull(Lb, U); r["argmax_psi1"] = box; r["boxes_psi1"] = k
        a1 = self.kl * hull(Lb, U) / 2
        U1, L1, b1, k1 = sup_1d(self.br1, arb(0), self.cbar)
        U2, L2, b2, k2 = sup_1d(self.br2, arb(0), self.cbar)
        r["sup_branch1"] = hull(L1, U1); r["sup_branch2"] = hull(L2, U2)
        r["argmax_branch1"] = b1; r["argmax_branch2"] = b2
        seg = pos(hull(L1, U1)).max(pos(hull(L2, U2)))
        EL, Elo, Ehi = self.curve()
        r["EL"], r["Elo"], r["Ehi"] = EL, Elo, Ehi
        r["a0_seg"] = seg
        r["a0_curve"] = amax(EL, Elo, Ehi)
        r["a1"] = a1
        r["a0"] = self.kl * seg.max(r["a0_curve"])
        return r


# ----------------------------------------------------------------------------------------------
# Section Chebyshev
# ----------------------------------------------------------------------------------------------
def Pi_plus(x):
    x = A(x)
    l = x.log()
    return 2 * arb(4).log() * x.sqrt() * l + 4 * x ** arb(Q(1, 3)) * l ** 2


def m_b(b, lam):
    x = 4 / b ** 2 * (-2 / (b * lam)).exp()
    y = 4 * (-2 / lam).exp()
    return x.min(y), x, y


# ----------------------------------------------------------------------------------------------
# Appendix A: the sharp quantities
# ----------------------------------------------------------------------------------------------
CKEYS = ("c1", "c2", "c3", "c4", "cTh", "ce", "cL", "Phi", "Ups")


def sharp(d, c, a1, a0, N):
    """Table sharp, Lemma A8 and the display before Lemma Sigma, evaluated at N"""
    pi, E = d.pi, d.E
    N = A(N); L = N.log(); Ns = d.Ns
    lam, kap, km = d.lam, d.kap, d.km
    sN = N.sqrt()
    c1, c2, c3, c4, cTh, ce, cL, Phi, Ups = (c[k] for k in CKEYS)
    n1, nz = d.n1, d.nz
    i2 = 1 / Ns.sqrt()
    U0 = L / 2 + (pi * lam / km + i2).log()
    U1 = L / 2 + (pi * lam / km + (E + 1) * i2).log()
    U2 = L / 2 + ((E + 1) * kap + pi * lam / km).log()
    U3 = L / 2 + (2 * pi * lam / km + i2).log()
    U4 = L / 2 + (2 * pi * lam / kap + i2).log()
    ws = i2 / lam + pi / km

    def Usharp(x, v):
        return 1 / (2 * pi).sqrt() * (x * (4 + 2 / E + v) + v * v / 2 + v / E + 2 / E)

    A01z = d.A01(nz); A1z = d.A1(nz)

    def Rsharp(x):
        return 1 + d.cA0 * x + A01z + Usharp(x + arb(3).log() + cL, arb(0))

    lk = L / 2 + kap.log()                    # log(kappa sqrt N)
    lamN = lam * N
    llN = lamN.log()
    Th = lk / arb(2).log() * llN + cTh * lk    # Theta^+(kappa sqrt N)
    R1 = 1 + Phi + Ups                        # R^+_1
    C0 = 1 + Phi + 2 * Ups
    sig = (kap.sqrt() * N ** arb(Q(1, 4)) * (Rsharp(lk) + llN + pi / 2 + Th)
           + N ** arb(Q(-1, 4)) * (kap / lam + 2 * pi / kap).sqrt() * Usharp((3 * kap * sN).log() + cL, U4)
           + Th + kap / pi * sN * (1 + lk / arb(2).log()))
    l2 = L + (lam / 2).log()
    epsS = ((lamN / 2).sqrt() * (4 / E + Phi * (3 * l2 + 1 / E)) + 2 * arb(2).sqrt() / E * Phi
            + C0 * (3 * l2 + 1 / E) + 2 * C0 / E * (2 / lamN).sqrt() + 2 + ce)
    XPhi = (3 * A1z * c1 / pi * lamN.sqrt() * (1 + lk)
            + 2 * c2 * lam / km.sqrt() * N ** arb(Q(3, 4)) * (n1 * U1 + n1 + nz / E))
    h1 = R1 + ws.sqrt() * N ** arb(Q(-1, 4)) * Usharp(arb(3).log() + cL, U0)
    Xh = c1 / pi * U3 * (1 + lk) * (Th + h1)
    XTh = c1 / pi * U3 * kap * sN * (llN + cTh * lk)
    epsI = epsS + lam * sN / (8 * km) + 2 * (XPhi + Xh + XTh)
    As = d.cA * lk + A1z
    Bs = n1 * U2 + n1 + nz / E
    JPhi = 2 * lam ** 2 * N ** 2 / pi * c1 * (1 + lk) * (As + pi.sqrt() * Bs * U3.sqrt()) ** 2
    hQ = Rsharp(lk) + llN + pi / 2 + 2 * Th + ws.sqrt() * N ** arb(Q(-1, 4)) * Usharp((3 * kap * sN).log() + cL, U0)
    Jh = lamN / 2 * c1 * (1 + lk) * hQ ** 2

    def p1(v):
        return (-arb(2)).exp() * v ** 3 + arb(Q(15, 8)) * v ** 2 * (v + 3)

    def p2(v):
        return 14 * v ** 3 + 12 * v ** 2 + 24 * v + 24

    V1 = 4 * c3 ** 2 * c4 / (km ** 2 * N) * lamN ** 3 * p1(1 + llN)
    V2 = 2 * c3 ** 2 * c4 * kap ** 4 * N ** 2 / pi ** 5 * p2(1 + (2 * kap ** 2 * N / pi).log())
    i0 = lam / 2 * ((lam / (2 * km)).log() - 2 * arb.const_euler() - arb(Q(1, 4))) + c1 * kap ** 2 / pi ** 2
    N54 = N ** arb(Q(-5, 4)) * L ** arb(Q(-3, 2))
    q = {}
    q["Delta"] = a1 + a0 / L + sig / (N ** arb(Q(3, 4)) * L)
    q["i0"] = i0
    q["I"] = lam / 4 + pos(i0) / L + epsI / (N * L)
    q["J"] = 2 * N54 * (JPhi.sqrt() + Jh.sqrt())
    q["V"] = N54 * (V1.sqrt() + V2.sqrt())
    n52 = N ** arb(Q(5, 2)) * L ** 3
    q["six"] = [q["Delta"], q["I"], JPhi / n52, Jh / n52, V1 / n52, V2 / n52]
    q["sigma"] = sig; q["epsS"] = epsS; q["epsI"] = epsI; q["XPhi"] = XPhi; q["Xh"] = Xh; q["XTh"] = XTh
    q["h1"] = h1; q["hQ"] = hQ; q["JPhi"] = JPhi; q["Jh"] = Jh; q["V1"] = V1; q["V2"] = V2
    q["U"] = [U0, U1, U2, U3, U4]; q["ws"] = ws; q["R1"] = R1; q["C0"] = C0; q["A1z"] = A1z; q["A01z"] = A01z
    return q


QN = ("Delta", "I", "JPhi", "Jh", "V1", "V2")


def forms_monomials(d, c, a1, a0):
    """own derivation of the affine forms (slope, constant) and of the monomials of eq. (Estar).
    form j -> (s_j, k_j) with f_j = s_j L + k_j;  monomial -> (quantity, a, {j: b_j}, coefficient for normalized forms)"""
    pi, E = d.pi, d.E
    lam, kap, km, Ns = d.lam, d.kap, d.km, d.Ns
    c1, c2, c3, c4, cTh, ce, cL, Phi, Ups = (c[k] for k in CKEYS)
    n1, nz = d.n1, d.nz
    i2 = 1 / Ns.sqrt(); h = arb(Q(1, 2)); o = arb(1)
    s2pi = (2 * pi).sqrt(); lg2 = arb(2).log(); lg3 = arb(3).log()
    A01z = d.A01(nz); A1z = d.A1(nz); R1 = 1 + Phi + Ups; C0 = 1 + Phi + 2 * Ups
    f = {}
    f[1] = (o, arb(0))
    f[2] = (o, (lam / 2).log())
    f[3] = (o, lam.log())
    f[4] = (h, kap.log())
    f[5] = (o, 1 + lam.log())
    f[6] = (o, 1 + (2 * kap ** 2 / pi).log())
    f[7] = (h, (2 * pi * lam / km + i2).log())
    f[8] = (h, (pi * lam / km + (E + 1) * i2).log())
    f[9] = (h, (pi * lam / km + i2).log())
    f[10] = (h, ((E + 1) * kap + pi * lam / km).log())
    f[11] = (h, (2 * pi * lam / kap + i2).log())

    def lin(terms, const):
        s = arb(0); k = A(const)
        for co, j in terms:
            s += co * f[j][0]; k += co * f[j][1]
        return (s, k)

    f[12] = lin([(1 / lg2, 4)], 1)
    f[13] = lin([(o, 4)], lg3 + cL)
    f[14] = lin([(o, 11)], 4 + 2 / E)
    f[15] = lin([(1 / E, 11)], 2 / E)
    cst = 1 + A01z + 2 / E / s2pi + pi / 2
    f[16] = lin([(d.cA0 + cTh, 4), ((4 + 2 / E) / s2pi, 13), (o, 3)], cst)
    f[17] = lin([(3 * Phi, 2)], Phi / E + 4 / E)
    f[18] = lin([(3 * C0, 2)], C0 / E + 2 * arb(2).sqrt() * Phi / E + 2 + ce)
    f[19] = lin([(o, 4)], 1)
    f[20] = lin([(n1, 8)], n1 + nz / E)
    f[21] = lin([(cTh, 4)], R1)
    x0 = lg3 + cL
    f[22] = lin([(x0 + 1 / E, 9)], x0 * (4 + 2 / E) + 2 / E)
    f[23] = lin([(o, 3), (cTh, 4)], 0)
    f[24] = lin([(d.cA, 4)], A1z)
    f[25] = lin([(n1, 10)], n1 + nz / E)
    f[26] = lin([(d.cA0 + 2 * cTh, 4), ((4 + 2 / E) / s2pi, 13), (o, 3)], cst)
    f[27] = lin([(o, 9)], 4 + 2 / E)
    f[28] = lin([(1 / E, 9)], 2 / E)
    f[29] = lin([(o, 5)], 3)
    f[30] = lin([(arb(24), 6)], 24)
    M = []

    def add(qn, a, co, fac):
        cc = A(co)
        for j, e in fac.items():
            if j != 1:
                cc = cc * (f[j][0] ** arb(e) if e != 1 else f[j][0])
        M.append((qn, Q(*a) if isinstance(a, tuple) else Q(a), {j: Q(e) if not isinstance(e, fmpq) else e for j, e in fac.items()}, cc))

    # Delta^sharp
    add("Delta", 0, a1, {})
    add("Delta", 0, a0, {1: -1})
    sk = kap.sqrt(); w = (kap / lam + 2 * pi / kap).sqrt() / s2pi
    add("Delta", (1, 2), sk, {1: -1, 16: 1})
    add("Delta", (1, 2), sk / lg2, {1: -1, 3: 1, 4: 1})
    add("Delta", 1, w, {1: -1, 13: 1, 14: 1})
    add("Delta", 1, w / 2, {1: -1, 11: 2})
    add("Delta", 1, w, {1: -1, 15: 1})
    add("Delta", (3, 4), 1 / lg2, {1: -1, 3: 1, 4: 1})
    add("Delta", (3, 4), cTh, {1: -1, 4: 1})
    add("Delta", (1, 4), kap / pi, {1: -1, 12: 1})
    # I^sharp
    i0 = lam / 2 * ((lam / (2 * km)).log() - 2 * arb.const_euler() - arb(Q(1, 4))) + c1 * kap ** 2 / pi ** 2
    add("I", 0, lam / 4, {})
    add("I", 0, pos(i0), {1: -1})
    add("I", (1, 2), (lam / 2).sqrt(), {1: -1, 17: 1})
    add("I", 1, o, {1: -1, 18: 1})
    add("I", (3, 2), 2 * C0 / E * (2 / lam).sqrt(), {1: -1})
    add("I", (1, 2), lam / (8 * km), {1: -1})
    add("I", (1, 2), 6 * A1z * c1 / pi * lam.sqrt(), {1: -1, 19: 1})
    add("I", (1, 4), 4 * c2 * lam / km.sqrt(), {1: -1, 20: 1})
    ws = i2 / lam + pi / km
    x = 2 * c1 / pi
    add("I", 1, x / lg2, {1: -1, 3: 1, 4: 1, 7: 1, 19: 1})
    add("I", 1, x, {1: -1, 7: 1, 19: 1, 21: 1})
    add("I", (5, 4), x * ws.sqrt() / s2pi, {1: -1, 7: 1, 19: 1, 22: 1})
    add("I", (5, 4), x * ws.sqrt() / s2pi / 2, {1: -1, 7: 1, 9: 2, 19: 1})
    add("I", (1, 2), x * kap, {1: -1, 7: 1, 23: 1})
    # J_Phi
    x = 2 * lam ** 2 / pi * c1
    add("JPhi", (1, 2), x, {1: -3, 19: 1, 24: 2})
    add("JPhi", (1, 2), x * 2 * pi.sqrt(), {1: -3, 7: Q(1, 2), 19: 1, 24: 1, 25: 1})
    add("JPhi", (1, 2), x * pi, {1: -3, 7: 1, 19: 1, 25: 2})
    # J_h : (g1+g2+g3+g4+g5)^2
    x = lam / 2 * c1
    y = ws.sqrt() / s2pi
    parts = [(o, 0, {26: 1}), (2 / lg2, 0, {3: 1, 4: 1}), (y, 1, {13: 1, 27: 1}), (y / 2, 1, {9: 2}), (y, 1, {28: 1})]
    for i in range(5):
        for j in range(i, 5):
            ci, ai, fi = parts[i]; cj, aj, fj = parts[j]
            fac = {1: -3, 19: 1}
            for g in (fi, fj):
                for kk, e in g.items():
                    fac[kk] = fac.get(kk, 0) + e
            add("Jh", (6 + ai + aj, 4), x * ci * cj * (1 if i == j else 2), fac)
    # V_1, V_2
    x = 4 * c3 ** 2 * c4 / km ** 2 * lam ** 3
    add("V1", (1, 2), x * (-arb(2)).exp(), {1: -3, 5: 3})
    add("V1", (1, 2), x * arb(Q(15, 8)), {1: -3, 5: 2, 29: 1})
    x = 2 * c3 ** 2 * c4 * kap ** 4 / pi ** 5
    add("V2", (1, 2), x * 14, {1: -3, 6: 3})
    add("V2", (1, 2), x * 12, {1: -3, 6: 2})
    add("V2", (1, 2), x, {1: -3, 30: 1})
    return f, M


def eval_monomials(f, M, N):
    N = A(N); L = N.log()
    r = {k: arb(0) for k in QN}
    for qn, a, fac, co in M:
        t = co * N ** arb(-a)
        for j, e in fac.items():
            y = L + f[j][1] / f[j][0]
            t = t * y ** arb(e)
        r[qn] += t
    return [r[k] for k in QN]


def margins(f, M, L0):
    """a - sum_{b_j>0} b_j/(L0+xi_j) and the sum of positive exponents"""
    out = []
    for qn, a, fac, co in M:
        s = arb(0); tot = Q(0)
        for j, e in fac.items():
            if e > 0:
                s += arb(e) / (L0 + f[j][1] / f[j][0]); tot += e
        out.append((arb(a) - s, tot))
    return out


def constant(d, c, C2m, a, N=None):
    """eq. (C)"""
    N = d.Ns if N is None else N
    q = sharp(d, c, a["a1"], a["a0"], N)
    r = dict(q=q)
    r["Kst"] = (q["Delta"] * q["I"].sqrt() + q["J"] + q["V"]) ** 2
    r["f_b"] = 1 / (1 - 1 / d.b.sqrt())
    r["C2m"] = C2m
    r["C2m^-2"] = 1 / C2m ** 2
    mb, m1, m2 = m_b(d.b, d.lam)
    r["mb"] = mb; r["1/mb"] = 1 / mb; r["mb_entries"] = (m1, m2)
    r["eta"] = Pi_plus(d.Ns) / (2 * C2m * d.Ns)
    r["pref"] = r["f_b"] * r["C2m^-2"] / (1 - r["eta"]) ** 2 / mb
    r["last"] = d.Ns / (2 * d.X0.sqrt() * d.X0.log() ** 3)
    r["C'"] = r["pref"] * r["Kst"]
    r["C"] = r["C'"] + r["last"]
    r["Clead"] = r["pref"] * d.lam * a["a1"] ** 2 / 4
    return r


def conditions(d, c, C2m, a):
    """all conditions on the parameters: eq. (params), and eq. (Estar) by the sufficient criterion A7p(2) at L_*"""
    P = d.P
    eta = Pi_plus(d.Ns) / (2 * C2m * d.Ns)
    con = {}
    con["lambda>0"] = bool(P.lam > 0)
    con["kappa>0"] = bool(P.kap > 0)
    con["b>1"] = bool(P.b > 1)
    con["lambda N_*>=4"] = bool(P.lam * P.Ns >= 4)
    con["kappa sqrt(N_*)>=2"] = bool(d.kap * d.Ns.sqrt() >= 2)
    con["kappa_->0"] = bool(d.km > 0)
    con["e^3<=N_*"] = bool(arb(3).exp() <= d.Ns)
    con["N_*<=X_0"] = bool(P.Ns <= P.X0)
    con["eta_*<1"] = bool(eta < 1)
    f, M = forms_monomials(d, c, a["a1"], a["a0"])
    con["base forms positive at L_*"] = all(bool(f[j][0] * d.Ls + f[j][1] > 0) for j in range(1, 12))
    con["slopes positive"] = all(bool(f[j][0] > 0) for j in f)
    con["coefficients c>=0"] = all(bool(m[3] >= 0) for m in M)
    con["n_forms"] = len(f); con["n_monomials"] = len(M)
    con["Estar monomials"] = all(bool(x[0] >= 0) for x in margins(f, M, d.Ls))
    con["all"] = all(v for k, v in con.items() if isinstance(v, bool))
    return con, f, M


# ----------------------------------------------------------------------------------------------
# growth constants (label Gprime)
# ----------------------------------------------------------------------------------------------
def growth(d):
    pi, E = d.pi, d.E
    r = {}
    v0 = arb(Q(1378497, 200000))
    a = 5 / (7 * pi); x = arb(dec("0.22737"))
    l1 = (5 / (14 * pi)).log(); l2 = (19 / (14 * pi)).log()
    r["v0"] = v0; r["log5/14pi"] = l1; r["log19/14pi"] = l2; r["logv0"] = v0.log()
    r["d1"] = a + x + 2 / v0
    r["d0"] = a * (l1 - 1) + arb(Q(1, 4)) + x * l2 + 2 * ((1 + l2) / v0 + v0.log() - 1) - arb(Q(1, 2))
    r["nL-d1"] = d.nL - r["d1"]; r["nL-d0"] = d.nL - r["d0"]
    s = arb(Q(1, 2)) + x
    r["case2_bracket"] = s * (2 * pi).log() - 2 * arb(4).log() + arb(Q(7, 4))
    r["case2_nL-s"] = d.nL - s
    r["2Nz(e)"] = 2 * (arb(dec("3.88617")) - E / (2 * pi) * (2 * pi).log())
    r["nz-2Nz(e)"] = d.nz - r["2Nz(e)"]
    r["case4_slope"] = (1 + (2 * pi).log()) / pi - arb(dec("0.47534")) / E      # must be >0
    r["case4_identity"] = (arb(dec("7.29700")) - r["case4_slope"] * E) - (arb(dec("7.77234")) - E / pi * (1 + (2 * pi).log()))
    r["proof_ok"] = all(bool(z) for z in (r["nL-d1"] > 0, r["nL-d0"] > 0, r["case2_bracket"] > 0, r["case2_nL-s"] >= 0,
                                          r["nz-2Nz(e)"] >= 0, r["case4_slope"] > 0, r["case4_identity"].contains(0)))
    r["n_lower_bound"] = a + x

    # supremum over q>=3 on the line t=0 (y = log q >= log 3), as function of y
    def h(y):
        ell = y + l2
        P = a * (y + l1 - 1) + arb(Q(1, 4)) + x * ell + 2 * Log(1 + ell) - arb(Q(1, 2))
        return P / (y + 1)

    U, Lb, box, k = sup_1d(h, arb(3).log(), arb(200), tol=1e-14)
    # y>=200: tangent at v=200 gives an affine numerator A y + B; ratio (A y+B)/(y+1) is monotone
    v = arb(200)
    a1_ = a + x + 2 / v
    b1_ = a * (l1 - 1) + arb(Q(1, 4)) + x * l2 + 2 * ((1 + l2) / v + v.log() - 1) - arb(Q(1, 2))
    far = ((a1_ * 200 + b1_) / 201).max(a1_)
    r["sup_t0"] = hull(Lb, U); r["argmax_y"] = box; r["far_part_y>=200"] = far

    # floating-point search over the full (q,t) region
    pf = math.pi

    def Pq(y, t):
        ell = y + math.log((t + 2) / (2 * pf))
        return t / pf * (y + math.log(t / (2 * pf * math.e))) + 0.25 + 0.22737 * ell + 2 * math.log(1 + ell) - 0.5

    best = (-1, 0, 0)
    bestpos = (-1, 0, 0)
    for i in range(0, 601):
        y = math.log(3) + 30.0 * i / 600
        for j in range(0, 401):
            t = (j / 40.0) if j <= 200 else 5 * 1.04 ** (j - 200)
            G = y + math.log(t + math.e)
            val = (max(0.0, Pq(y, max(t, 5 / 7))) - t / pf * G) / G
            if val > best[0]:
                best = (val, y, t)
            if t > 0 and val > bestpos[0]:
                bestpos = (val, y, t)
    r["float_full_grid_best"] = best
    r["float_full_grid_best_t>0"] = bestpos
    return r




# ----------------------------------------------------------------------------------------------
# evaluation at the block size N = X_0
# ----------------------------------------------------------------------------------------------
def denominator(d, C2m, eta):
    """(1 - b^(-1/2)) (C_2^-)^2 (1 - eta)^2 m_b(lambda)"""
    mb, _, _ = m_b(d.b, d.lam)
    return (1 - 1 / d.b.sqrt()) * C2m ** 2 * (1 - eta) ** 2 * mb


def sub_monomials(M, qn):
    """monomials of eps_I#/N (from I#, qn='I') or sigma#/N^(3/4) (from Delta#, qn='Delta'):
    the monomials with a > 0, multiplied by L (exponent of f_1 raised by one)"""
    out = []
    for q_, a, fac, co in M:
        if q_ != qn or a == 0:
            continue
        g = dict(fac)
        g[1] = g.get(1, Q(0)) + 1
        if g[1] == 0:
            del g[1]
        out.append((q_, a, g, co))
    return out


def eval_list(f, Ms, N):
    N = A(N); L = N.log()
    s = arb(0)
    for _, a, fac, co in Ms:
        t = co * N ** arb(-a)
        for j, e in fac.items():
            t = t * (L + f[j][1] / f[j][0]) ** arb(e)
        s += t
    return s


def corollary(d, c, C2m, au, f, M, seed):
    """V1 and V2 at N = X_0; all conditions of V2"""
    X0 = d.X0
    q = sharp(d, c, au["a1"], au["a0"], X0)
    L0 = X0.log()
    u0 = 1 / L0
    lam = d.lam
    a1, a0 = au["a1"], au["a0"]
    r = {}
    r["L0=log X0"] = L0
    r["u0"] = u0
    # V1
    eta0 = Pi_plus(X0) / (2 * C2m * X0)
    den = denominator(d, C2m, eta0)
    F = q["Delta"] * q["I"].sqrt() + q["J"] + q["V"]
    r["Delta#(X0)"] = q["Delta"]
    r["I#(X0)"] = q["I"]
    r["J#(X0)"] = q["J"]
    r["V#(X0)"] = q["V"]
    r["F(X0)"] = F
    r["eta(X0)"] = eta0
    r["denominator"] = den
    r["C_cor_V1"] = F ** 2 / den
    # V2
    i0 = q["i0"]
    eI = q["epsI"] / X0
    i1 = i0 + eI
    s = q["sigma"] / X0 ** arb(Q(3, 4))
    dd = a0 + s
    h0 = dd * lam / 2 + a1 * i1
    hu0 = h0 + 3 * dd * i1 * u0
    Iq = lam / 4 + i1 * u0
    Ip = lam / 4 + i0 / L0 + q["epsI"] / (X0 * L0)
    r["i0"] = i0
    r["epsI#(X0)/X0"] = eI
    r["i1"] = i1
    r["sigma#(X0)/X0^(3/4)"] = s
    r["d"] = dd
    r["h(0)"] = h0
    r["h(u0)"] = hu0
    r["lambda/4+i1*u0"] = Iq
    r["I'(X0)"] = Ip
    r["a1+d*u0"] = a1 + dd * u0
    r["C_cor_V2"] = (q["Delta"] * Ip.sqrt() + q["J"] + q["V"]) ** 2 / den
    # consistency of the two ways of writing the same numbers
    cons = {"I'(X0) = lambda/4 + i1 u0 (overlap)": bool(Ip.overlaps(Iq)),
            "Delta#(X0) = a1 + d u0 (overlap)": bool(q["Delta"].overlaps(a1 + dd * u0)),
            "I'(X0) < I#(X0)": bool(Ip < q["I"])}
    # monomials of eps_I#/N and sigma#/N^(3/4)
    ME = sub_monomials(M, "I")
    MS = sub_monomials(M, "Delta")
    rnd = random.Random(seed)
    idE, idS = [], []
    pts = [d.Ns, X0] + [arb(fmpq(int(math.exp(31.8003 + rnd.random() * 60)))) for _ in range(10)]
    for N in pts:
        qq = sharp(d, c, a1, a0, N)
        x = qq["epsI"] / N; y = eval_list(f, ME, N)
        idE.append(bool(x.overlaps(y)) and float((x - y).abs_upper() / abs(x).lower()) < 1e-40)
        x = qq["sigma"] / N ** arb(Q(3, 4)); y = eval_list(f, MS, N)
        idS.append(bool(x.overlaps(y)) and float((x - y).abs_upper() / abs(x).lower()) < 1e-40)
    Ls = d.Ls

    def mlist(Ms):
        out = []
        for _, a, fac, co in Ms:
            sm = arb(0)
            okpos = True
            for j, e in fac.items():
                v = Ls + f[j][1] / f[j][0]
                if not v > 0:
                    okpos = False
                if e > 0:
                    sm += arb(e) / v
            out.append(dict(a=str(a), factors={("f%d" % j): str(e) for j, e in sorted(fac.items())}, c=co, margin=arb(a) - sm,
                            forms_positive_at_Lstar=okpos))
        return out

    mE = mlist(ME); mS = mlist(MS)
    r["monomials_epsI/N"] = mE
    r["monomials_sigma/N^(3/4)"] = mS
    cond = {}
    cond["i1 < 0"] = bool(i1 < 0)
    cond["lambda/4 + i1 u0 > 0"] = bool(Iq > 0)
    cond["h(0) > 0"] = bool(h0 > 0)
    cond["h(u0) > 0"] = bool(hu0 > 0)
    cond["eps_I#/N: %d monomials, every margin > 0" % len(mE)] = all(bool(m["margin"] > 0) for m in mE)
    cond["sigma#/N^(3/4): %d monomials, every margin > 0" % len(mS)] = all(bool(m["margin"] > 0) for m in mS)
    cond["all forms of these monomials positive at L_*"] = all(m["forms_positive_at_Lstar"] for m in mE + mS)
    cond["all coefficients c >= 0"] = all(bool(m["c"] >= 0) for m in mE + mS)
    cond["eps_I#/N equals the sum of its monomials (12 values of N)"] = all(idE)
    cond["sigma#/N^(3/4) equals the sum of its monomials (12 values of N)"] = all(idS)
    cond_v1 = {"eta(X0) < 1": bool(eta0 < 1), "X0 >= N_*": bool(d.X0 >= d.Ns), "X0 >= e^3": bool(d.X0 > arb(3).exp())}
    r["conditions_V2"] = cond
    r["conditions_V1"] = cond_v1
    r["consistency"] = cons
    r["min_margin_epsI/N"] = min((m["margin"] for m in mE), key=lambda z: float(z.mid()))
    r["min_margin_sigma/N^(3/4)"] = min((m["margin"] for m in mS), key=lambda z: float(z.mid()))
    return r


def to_q(p):
    """exact rational value of an exact ball (a point)"""
    m, e = p.man_exp()
    m, e = int(m), int(e)
    return fmpq(m) * fmpq(2) ** e if e >= 0 else fmpq(m) / fmpq(2) ** (-e)


def ceil2(x):
    """smallest number with two decimals that is >= the upper end of x"""
    n = to_q(A(x).upper()) * 100
    p, q = int(n.p), int(n.q)
    return fmpq(-((-p) // q), 100)


def floor_sig2(x):
    """lower end of x rounded down to two significant digits"""
    v = float(A(x).lower().mid())
    e = int(math.floor(math.log10(v))) - 1
    t = math.floor(v / 10 ** e)
    while arb(fmpq(t) * (fmpq(10) ** e if e >= 0 else 1 / fmpq(10) ** (-e))) > A(x).lower():
        t -= 1
    return t * 10 ** e


def _dround(p, n, upward):
    """decimal string of the exact point p with n significant digits, rounded upward or downward"""
    from decimal import Decimal
    q = to_q(p)
    if q == 0:
        return "0"
    neg = q < 0
    aq = -q if neg else q
    e = int(math.floor(math.log10(float(aq.p) / float(aq.q)))) if float(aq.q) != 0 else 0
    for _ in range(4):                                   # make 10^(n-1) <= aq / 10^(e-n+1) < 10^n
        s = e - n + 1
        m = aq / (fmpq(10) ** s) if s >= 0 else aq * fmpq(10) ** (-s)
        if m < fmpq(10) ** (n - 1):
            e -= 1
        elif m >= fmpq(10) ** n:
            e += 1
        else:
            break
    p_, q_ = int(m.p), int(m.q)
    k = -((-p_) // q_) if (upward != neg) else p_ // q_   # away from zero iff (upward and q>0) or (downward and q<0)
    v = Decimal(k).scaleb(s)
    if neg:
        v = -v
    return format(v, "f") if -8 <= e <= 8 else format(v, "E")


def dup(x, n):
    """upper end of x, rounded upward to n significant digits"""
    return _dround(A(x).upper(), n, True)


def ddown(x, n):
    """lower end of x, rounded downward to n significant digits"""
    return _dround(A(x).lower(), n, False)


def two_dec(qv):
    """decimal string of a rational with denominator dividing 100"""
    return "%.2f" % (int(qv.p) / int(qv.q)) if int(qv.q) in (1, 2, 4, 5, 10, 20, 25, 50, 100) else str(qv)


# ----------------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default=None, help="progress file (default: <out>/progress.txt)")
    ap.add_argument("--seed", type=int, default=20261231, help="only for the random values of N in the identity checks")
    ap.add_argument("--smoke", action="store_true")
    a_ = ap.parse_args()
    if os.name == "nt":                                    # low priority (IDLE_PRIORITY_CLASS)
        try:
            import ctypes
            k32 = ctypes.windll.kernel32
            k32.SetPriorityClass(k32.GetCurrentProcess(), 0x00000040)
        except Exception:
            pass
    ctx.prec = PREC
    cut = 10 ** 6 if a_.smoke else 10 ** 8
    nint = 4000 if a_.smoke else 200000
    os.makedirs(a_.out, exist_ok=True)
    logf = open(os.path.join(a_.out, "log.txt"), "w", encoding="utf-8")
    prog = a_.progress or os.path.join(a_.out, "progress.txt")
    T0 = datetime.now()
    clock = time.time()

    def log(*x):
        s = " ".join(str(y) for y in x)
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    last = [0.0]
    stage_t0 = [time.time()]

    def progress(stage, done, total, state="running", force=False):
        t = time.time()
        if not force and t - last[0] < 10 and done < total:
            return
        last[0] = t
        eta = "-"
        if 0 < done < total:
            eta = str(datetime.now() + timedelta(seconds=(t - stage_t0[0]) * (total - done) / done))[:19]
        with open(prog, "w", encoding="utf-8") as fh:
            fh.write("run: corollary_X0_independent%s\nstage: %s\ndone/total in this stage: %d/%d (%.1f%%)\nstart: %s\nlast update: %s\n"
                     "ESTIMATED end of this stage (from the observed speed): %s\nstatus: %s\n" %
                     (" (smoke)" if a_.smoke else "", stage, done, total, 100.0 * done / total, str(T0)[:19],
                      str(datetime.now())[:19], eta, state))

    with open(os.path.abspath(__file__), "rb") as fh:
        me = hashlib.sha256(fh.read()).hexdigest()
    with open(os.path.join(a_.out, "command.txt"), "w", encoding="utf-8") as fh:
        fh.write("cwd: %s\n%s -B %s\n" % (os.getcwd(), sys.executable, " ".join(sys.argv)))
    with open(os.path.join(a_.out, "seeds.txt"), "w", encoding="utf-8") as fh:
        fh.write("seed=%d (only the random values of N in the identity checks; everything else is deterministic)\n" % a_.seed)
    import flint
    with open(os.path.join(a_.out, "env.txt"), "w", encoding="utf-8") as fh:
        fh.write("python %s\nplatform %s\nprocessor %s\nlogical cpus %s\npython-flint %s, FLINT %s\narb precision (bits) %d\n"
                 "processes 1 (no worker pool), priority low\n" %
                 (sys.version, platform.platform(), platform.processor(), os.cpu_count(), flint.__version__,
                  flint.__FLINT_VERSION__, PREC))
        fh.write("sha256 numerics/independent4/corollary_X0_independent.py %s\n" % me)
        cfa = os.path.join(os.path.dirname(os.path.abspath(__file__)), "C_from_article.py")
        if os.path.isfile(cfa):
            with open(cfa, "rb") as gh:
                fh.write("sha256 numerics/independent4/C_from_article.py %s (source of the computing functions; not imported)\n"
                         % hashlib.sha256(gh.read()).hexdigest())
    log("corollary_X0_independent;", "smoke" if a_.smoke else "full", "; precision", PREC, "bits; prime cut", cut,
        "; boxes of the Riemann sums", nint, "; seed", a_.seed, "; start", str(T0)[:19])
    log("program sha256", me)
    met = dict(program_sha256=me, smoke=a_.smoke, prec=PREC, cut=cut, n_riemann=nint, seed=a_.seed)

    # ---- auxiliary constants
    stage_t0[0] = time.time()
    progress("prime products (one process)", 0, 1, force=True)
    pr = prime_constants(10 ** 4, cut, 1, progress)
    log("primes counted:", {k: v[6] for k, v in pr.items()}, "; %.1f s" % (time.time() - clock))
    B = bounds_from_products(pr[cut], cut, cut)
    cTh = c_theta()
    ce = c_e()

    def cL_of(x):
        return x + arb.pi().log() + arb.pi() / 2 + arb(Q(76, 27))

    cL = cL_of(B["cLam"].upper())
    stage_t0[0] = time.time()
    progress("integrals", 1, 4, force=True)
    I = integrals(cL.upper(), nint)
    log("integrals done; %.1f s" % (time.time() - clock))
    stage_t0[0] = time.time()
    progress("suprema", 2, 4, force=True)
    P0 = Par()
    d0 = Der(P0)
    a = d0.a1a0()
    log("a_1, a_0 done; %.1f s" % (time.time() - clock))
    U = dict(c1=up(B["c1"]), c2=up(B["c2"]), c3=up(B["c3"]), c4=up(B["c4"]), cTh=up(cTh), ce=up(ce), cL=up(cL),
             Phi=up(I["Phi_riemann"]), Ups=up(I["Ups_riemann"]))
    C2m = lo(B["C2m"])
    au = dict(a, a1=up(a["a1"]), a0=up(a["a0"]))

    log("\n## auxiliary constants (enclosures; the upper end is inserted, for C_2^- the lower end)")
    aux = dict(c1=B["c1"], c2=B["c2"], c3=B["c3"], c4=B["c4"], C2m=B["C2m"], cLam=B["cLam"], cTh=cTh, ce=ce, cL=cL,
               Phi_riemann=I["Phi_riemann"], Ups_riemann=I["Ups_riemann"], Phi_tight=I["Phi_tight"], Ups_tight=I["Ups_tight"],
               a1=a["a1"], a0=a["a0"])
    for k, v in aux.items():
        log("  %-12s %s   upper %s   lower %s" % (k, st(v, 22), dup(v, 16), ddown(v, 16)))

    # ---- check at N_*
    stage_t0[0] = time.time()
    progress("check at N_* and conditions", 3, 5, force=True)
    R = constant(d0, U, C2m, au)
    log("\n## check at N = N_* (formula of the theorem)")
    for k in ("pref", "Kst", "eta", "mb", "last", "C'", "C", "Clead"):
        log("  %-6s %s   upper %s" % (k, st(R[k], 22), dup(R[k], 16)))
    for k in ("Delta", "I", "J", "V", "i0"):
        log("  %-6s(N_*) %s" % (k, st(R["q"][k], 22)))
    chk = {"C <= 311/100": bool(R["C"] <= arb(Q(311, 100))),
           "C' (without the N_*/2 term) <= 291/100": bool(R["C'"] <= arb(Q(291, 100)))}
    con, f, M = conditions(d0, U, C2m, au)
    log("  conditions on the parameters and (Estar) at L_*:", {k: v for k, v in con.items()})
    rnd = random.Random(a_.seed)
    ident = []
    for n in range(12):
        L = 31.8003 + rnd.random() * 60
        N = arb(fmpq(int(math.exp(L)))) if n else d0.Ns
        s6 = sharp(d0, U, au["a1"], au["a0"], N)["six"]
        e6 = eval_monomials(f, M, N)
        ident.append(all(bool(x.overlaps(y)) and float((x - y).abs_upper() / abs(x).lower()) < 1e-40 for x, y in zip(s6, e6)))
    chk["six quantities = sums of %d monomials in %d forms (12 values of N)" % (len(M), len(f))] = all(ident)
    chk["conditions (params), (Estar) at N_*"] = bool(con["all"])
    g = growth(d0)
    chk["numerical inequalities for the growth constants"] = bool(g["proof_ok"])
    mg = margins(f, M, d0.Ls)
    pos_m = [x[0] for x, m in zip(mg, M) if m[1] > 0]
    log("  smallest (Estar) margin over the %d monomials with a > 0: %s" % (len(pos_m), st(min(pos_m, key=lambda z: float(z.mid())), 12)))
    for k, v in chk.items():
        log("  %-72s %s" % (k, "holds" if v else "FAILS"))

    # ---- evaluation at N = X_0
    progress("evaluation at N = X_0", 4, 5, force=True)
    r = corollary(d0, U, C2m, au, f, M, a_.seed)
    log("\n## evaluation at N = X_0 = 4*10^18 (definitions with N_* unchanged)")
    keys1 = ("Delta#(X0)", "I#(X0)", "J#(X0)", "V#(X0)", "F(X0)", "eta(X0)", "denominator", "C_cor_V1")
    keys2 = ("i0", "epsI#(X0)/X0", "i1", "sigma#(X0)/X0^(3/4)", "d", "u0", "L0=log X0", "h(0)", "h(u0)", "lambda/4+i1*u0",
             "I'(X0)", "a1+d*u0", "C_cor_V2")
    log("V1:")
    for k in keys1:
        log("  %-22s %s   [%s, %s]" % (k, st(r[k], 22), ddown(r[k], 15), dup(r[k], 15)))
    log("  conditions V1:", r["conditions_V1"])
    log("V2:")
    for k in keys2:
        log("  %-22s %s   [%s, %s]" % (k, st(r[k], 22), ddown(r[k], 15), dup(r[k], 15)))
    log("  consistency:", r["consistency"])
    log("  monomials of eps_I#(N)/N (margin a - sum_{b_j>0} b_j/(L_*+xi_j)):")
    for i, m in enumerate(r["monomials_epsI/N"]):
        log("    %2d a=%-4s c=%-26s margin=%s factors %s" % (i + 1, m["a"], st(m["c"], 12), st(m["margin"], 12), m["factors"]))
    log("  monomials of sigma#(N)/N^(3/4):")
    for i, m in enumerate(r["monomials_sigma/N^(3/4)"]):
        log("    %2d a=%-4s c=%-26s margin=%s factors %s" % (i + 1, m["a"], st(m["c"], 12), st(m["margin"], 12), m["factors"]))
    log("  conditions V2:")
    for k, v in r["conditions_V2"].items():
        log("    %-66s %s" % (k, v))
    v1ok = all(r["conditions_V1"].values())
    v2ok = v1ok and all(r["conditions_V2"].values())
    pr1 = ceil2(r["C_cor_V1"]); pr2 = ceil2(r["C_cor_V2"])
    dg = arb(dec(DGP_LOWER))
    ratio = {"V1, rigorous upper bound": dg / up(r["C_cor_V1"]), "V2, rigorous upper bound": dg / up(r["C_cor_V2"]),
             "V1, printed constant": dg / arb(pr1), "V2, printed constant": dg / arb(pr2),
             "current 2.91": dg / arb(Q(291, 100))}
    log("\n## results")
    log("  C_cor^V1 <= %s  -> two decimals up: %s   (all V1 conditions hold: %s)" % (dup(r["C_cor_V1"], 16), two_dec(pr1), v1ok))
    log("  C_cor^V2 <= %s  -> two decimals up: %s   (all V2 conditions hold: %s)" % (dup(r["C_cor_V2"], 16), two_dec(pr2), v2ok))
    log("  ratio %s / constant, lower end, and rounded down to two significant digits:" % DGP_LOWER)
    for k, v in ratio.items():
        log("    %-28s >= %s   -> more than %s" % (k, ddown(v, 12), floor_sig2(v)))

    # ---- second set of inputs: the decimal upper bounds of the auxiliary-constant table (rounded up, 6 digits)
    Pd = dict(c1="1.94360", c2="3.07232", c3="4.43108", c4="9.31118", cTh="0.521866", ce="0.174233", cL="7.03947",
              Phi="10.9562", Ups="5.08558")
    Up = {k: arb(dec(v)) for k, v in Pd.items()}
    aup = dict(au, a1=arb(dec("0.525336")), a0=arb(dec("3.26442")))
    C2p = arb(dec("0.66016"))
    inp_ok = all(bool(Up[k] >= U[k]) for k in Pd) and bool(aup["a1"] >= au["a1"]) and bool(aup["a0"] >= au["a0"]) and bool(C2p <= C2m)
    _, fp, Mp = conditions(d0, Up, C2p, aup)
    rp = corollary(d0, Up, C2p, aup, fp, Mp, a_.seed)
    log("\n## same evaluation with the six-digit decimal upper bounds of the auxiliary constants (a_1 0.525336, a_0 3.26442, C_2^- 0.66016)")
    log("  these decimals are valid bounds for the computed enclosures:", inp_ok)
    log("  C_cor^V1 <= %s   C_cor^V2 <= %s   V2 conditions: %s" % (dup(rp["C_cor_V1"], 16),
                                                                  dup(rp["C_cor_V2"], 16),
                                                                  all(rp["conditions_V2"].values())))

    def J(x):
        x = A(x)
        return dict(enclosure=st(x, 22), lower=ddown(x, 18), upper=dup(x, 18))

    met["aux"] = {k: J(v) for k, v in aux.items()}
    met["check_N_star"] = {k: J(R[k]) for k in ("C", "C'", "Kst", "pref", "eta", "mb", "last", "Clead")}
    met["check_N_star"].update({k + "(N_*)": J(R["q"][k]) for k in ("Delta", "I", "J", "V", "i0")})
    met["check_N_star_checks"] = chk
    met["conditions_N_star"] = {k: v for k, v in con.items()}
    met["V1"] = {k: J(r[k]) for k in keys1}
    met["V1"]["conditions"] = r["conditions_V1"]
    met["V1"]["all_conditions_hold"] = v1ok
    met["V1"]["printed_two_decimals_up"] = two_dec(pr1)
    met["V2"] = {k: J(r[k]) for k in keys2}
    met["V2"]["conditions"] = r["conditions_V2"]
    met["V2"]["all_conditions_hold"] = v2ok
    met["V2"]["printed_two_decimals_up"] = two_dec(pr2)
    met["V2"]["min_margin_epsI/N"] = J(r["min_margin_epsI/N"])
    met["V2"]["min_margin_sigma/N^(3/4)"] = J(r["min_margin_sigma/N^(3/4)"])
    met["V2"]["monomials_epsI/N"] = [dict(a=m["a"], factors=m["factors"], c=J(m["c"]), margin=J(m["margin"]),
                                          forms_positive_at_Lstar=m["forms_positive_at_Lstar"]) for m in r["monomials_epsI/N"]]
    met["V2"]["monomials_sigma/N^(3/4)"] = [dict(a=m["a"], factors=m["factors"], c=J(m["c"]), margin=J(m["margin"]),
                                                 forms_positive_at_Lstar=m["forms_positive_at_Lstar"]) for m in r["monomials_sigma/N^(3/4)"]]
    met["consistency"] = r["consistency"]
    met["ratio_other_constant"] = {"lower_bound_used": DGP_LOWER,
                                   "ratios": {k: dict(lower=ddown(v, 18), rounded_down_2_significant=floor_sig2(v))
                                              for k, v in ratio.items()}}
    met["decimal_table_inputs"] = dict(inputs=Pd, a1="0.525336", a0="3.26442", C2m="0.66016", inputs_valid=inp_ok,
                                       C_cor_V1=J(rp["C_cor_V1"]), C_cor_V2=J(rp["C_cor_V2"]),
                                       V2_conditions_hold=all(rp["conditions_V2"].values()))
    ok = all(chk.values()) and v1ok and v2ok and all(r["consistency"].values())
    met["all_checks_hold"] = ok
    met["seconds"] = round(time.time() - clock, 1)
    with open(os.path.join(a_.out, "metrics.json"), "w", encoding="utf-8") as fh:
        json.dump(met, fh, indent=1, ensure_ascii=False)
    log("\nall checks hold: %s; seconds %.1f" % (ok, met["seconds"]))
    progress("finished", 5, 5, state="finished" if ok else "finished: a check fails", force=True)
    logf.close()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
