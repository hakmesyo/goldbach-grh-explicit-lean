"""Faz 4d: Teorem A'nin C sabiti -- titiz aralik aritmetigi (python-flint / arb), on-kayitli parametre aramasi.

Calistirma (proje kokunden, proje sanal ortamiyla):
    <data>/venv/Scripts/python.exe -B code/numerics/C_4d.py --out results/4d_C/<damga>
Duman testi:
    ... C_4d.py --smoke --out results/4d_C_smoke/<damga> --progress results/_progress/4d_C_smoke.txt

Deterministiktir (rastgelelik yok); --seed yalniz kayit icindir.

Formul kaynaklari (code/notes/):
  C kutusu                      : lemmas_4c_part3.md §9.2 (Rev. 2)
  K^+_*, sharp-nicelikler       : lemmas_4c_part3.md §9.1 (Rev. 2) + lemmas_4c_part2.md §5.1 (degismeyen satirlar)
  a_1, a_0                      : lemmas_4c_part3.md §5R Lemma U (Rev. 1)
  sigma_S^#                     : lemmas_4c_part3.md §6 Lemma Sigma
  J^#, Z_0^# (2R), R^#          : lemmas_4c_part3.md §2 Lemma A8
  a_{1,n}, z_{1,n}, c_A, c_Z    : lemmas_4c_part3.md §4R.3 Lemma A6^sp(d)
  eps_A1^#, h_1^#, h_Q^#        : lemmas_4c_part3.md §3.4
  z_0, J_1(0), d_0, R_1         : lemmas_4c_part3.md §3.2, §3.6 Q8; part1 P3c(3), P3d
  (E*) acilim kurali, bicimler  : lemmas_4c_part3.md §12.1 (Rev. 2), §12.3; Lemma A7' §12.2
  n_0^{D1}, n_0^zeta            : lemmas_4c_part3.md §4R.2 Lemma G' (Rev. 1)
"""
import argparse
import heapq
import json
import math
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import constants_4d_pre as c  # noqa: E402
from flint import arb, arb_series, fmpq, ctx  # noqa: E402

ctx.prec = 120
PI, E, ONE, ZERO = c.PI, c.E, c.ONE, c.ZERO
SQPI = PI.sqrt()
S2P = (2 / PI).sqrt()          # sqrt(2/pi)
SP2 = (PI / 2).sqrt()          # sqrt(pi/2)
INV_S2PI = 1 / (2 * PI).sqrt()  # (2 pi)^{-1/2}
LOG2 = arb(2).log()
LOG3 = arb(3).log()
GAMMA_E = arb.const_euler()
N1 = 1 / PI

PROG = None
T0 = None


def A(x):
    """Fraction/int/fmpq -> arb (kesin rasyonel)."""
    if isinstance(x, arb):
        return x
    if isinstance(x, Fr):
        return arb(fmpq(x.numerator, x.denominator))
    return arb(x)


def up(x):
    """arb ust ucu, kesin nokta arb olarak."""
    return arb(c.exact_rat(x.upper()))


def iv2(x, k=12):
    return [str(c.dec_down(x, k)), str(c.dec_up(x, k))]


def fl(x):
    return float(c.exact_rat(x.mid()))


def flu(x):
    return float(c.exact_rat(x.upper()))


def progress(stage, done, total, status="calisiyor"):
    if PROG is None:
        return
    now = time.time()
    frac = done / total if total else 1.0
    eta = ""
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(T0 + (now - T0) / max(frac, 1e-9)).strftime("%Y-%m-%d %H:%M:%S")
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: 4d_C\nasama: {stage}\nbiten/toplam: {done}/{total} ({100*frac:.1f}%)\n"
                f"baslangic: {datetime.fromtimestamp(T0).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"TAHMIN bitis (bu asama, gozlenen hiza gore): {eta}\ndurum: {status}\n")


# ============================================================ titiz integraller (P3d, P3c(3))
def riemann(f, a, b, n):
    """int_a^b f kapsamasi: sum h * f([x_i, x_{i+1}]) (alt aralik aralik-degerlendirmesi)."""
    h = (b - a) / n
    s = ZERO
    for i in range(n):
        x0 = a + i * h
        x1 = a + (i + 1) * h
        s += f(arb.union(x0, x1))
    return s * h


def mW0p(t):  # -W_0'(t) = (pi^{3/2}/2) sinh(pi t) cosh(pi t)^{-3/2}
    ch = (PI * t).cosh()
    return PI * SQPI / 2 * (PI * t).sinh() / (ch * ch.sqrt())


def W0(t):
    return SQPI / (PI * t).cosh().sqrt()


def quad_constants(cL11, T, n, gamma1m, log):
    """z_0 = Z^+_zeta(0), J_1(0), Delta^zeta_K4(0; gamma1m)."""
    Ta = A(T)
    g1 = A(gamma1m)
    NZe = c.NZ_E
    part0 = 2 * NZe * (W0(ZERO) - W0(E))   # [0,e): 2N^+_zeta sabit (tam)

    def fz(t):
        return mW0p(t) * 2 * c.pos(c.Bz(t))

    n1 = max(1, int(n * fl((g1 - E) / (Ta - E))))
    I1 = riemann(fz, E, g1, n1)
    I2 = riemann(fz, g1, Ta, n - n1)
    cc = PI / 2
    tailz = arb(2).sqrt() * PI * SQPI * (-cc * Ta).exp() * (Ta * Ta / cc + 2 * Ta / cc ** 2 + 2 / cc ** 3)
    z0 = part0 + I1 + I2 + arb.union(ZERO, tailz)
    dK4 = part0 + I1

    def fj(t):
        return ((t + 2).log() + cL11) / ((PI * t).cosh().sqrt() * (arb(fmpq(1, 4)) + t * t).sqrt()) / SQPI

    Ij = riemann(fj, ZERO, Ta, n)
    tailj = arb(2).sqrt() * (1 + cL11 / Ta) * (2 / PI) * (-PI * Ta / 2).exp() / SQPI
    J10 = Ij + arb.union(ZERO, tailj)
    log(f"z0 in {z0}; Delta_K4(0;{gamma1m}) in {dK4}; J1(0) in {J10}; kuyruklar z:{tailz} j:{tailj}")
    return {"z0": z0, "J10": J10, "dK4": dK4, "part0": part0, "I_e_g1": I1, "I_g1_T": I2,
            "tail_z": tailz, "tail_j": tailj}


# ============================================================ n_0^{D1}, n_0^zeta (Lemma G' (Rev. 1)) -- yeniden dogrulama
def n0_split(q1, t1, xs, t1z, tol, log):
    q1a, t1a, xsa = A(q1), A(t1), A(xs)
    c.D1_ONLY = True
    nf0 = c.NONFINITE[0]
    lo, ub, pt, it = c.sup_box(q1a.log(), t1a, tol, log, max_iter=5_000_000)
    c.D1_ONLY = False
    box = arb.union(lo, ub)
    sub = t1a / PI * c.LOG2PIE
    a_lo, a_ub = c.sup_1d(lambda x: c.pos(c.Ecal(x) + c.q("0.25") - sub) / x, ONE, xsa, tol)
    tauI = c.amax(arb.union(a_lo, a_ub), c.C22737 + 2 * (1 + xsa).log() / xsa)
    x1 = (q1a * E).log()
    tauII = 5 / (7 * PI) + c.C22737 + 2 * (1 + x1).log() / x1
    nD1 = c.amax(c.amax(box, tauI), tauII)
    ent = {"box": box, "tau_I": tauI, "tau_II": tauII}
    act = max(ent, key=lambda k: flu(ent[k]))
    t1za = A(t1z)

    def rz(t):
        G = (t + E).log()
        return c.pos(2 * c.Nzeta(t) / G - t / PI)

    z_lo, z_ub = c.sup_1d(rz, ZERO, t1za, tol)
    Rz = -t1za / PI * c.LOG2PIE + 2 * c.B_C1 * t1za.log() + 2 * c.B_C2 * t1za.log().log() + 2 * c.B_C3
    nz = c.amax(arb.union(z_lo, z_ub), c.pos(Rz))
    lowD1 = 5 / (7 * PI) + c.C22737
    return {"n0D1": nD1, "n0z": nz, "n0D1_rat": c.dec_up(nD1, 6), "n0z_rat": c.dec_up(nz, 6),
            "D1_entries": ent, "D1_active": act, "D1_argmax": pt, "D1_iter": it,
            "D1_nonfinite": c.NONFINITE[0] - nf0, "zeta_sup_0_t1": arb.union(z_lo, z_ub), "zeta_tail": c.pos(Rz),
            "lower_D1": lowD1, "lower_zeta": 2 * c.NZ_E}


# ============================================================ sabitler
def constants(args, log):
    K = {}
    J = 8
    s = ZERO
    for j in range(J):
        s += (-arb(2) ** j).exp()
    K["cTheta"] = s + 2 * (-arb(2) ** J).exp()  # ust
    lam = c.von_mangoldt_small(80)
    ps = ZERO
    for nn in range(2, 81):
        if lam[nn] != 0:
            ps += lam[nn] * (-arb(nn)).exp()
    Ma = arb(80)
    K["ce"] = ps + (-Ma).exp() * (Ma.log() + 1 / Ma)  # ust
    t0 = time.time()
    eu = c.euler_and_clambda(args.prime_cut, args.prime_cut, log)
    log(f"Euler/c_Lambda {time.time()-t0:.1f}s")
    for k in ("c_8b", "c_half", "c_T", "c_g"):
        K[k] = eu[k]
    K["cL11"] = eu["c_Lambda_upper"] + PI.log() + PI / 2 + arb(fmpq(76, 27))
    K["C2m_rat"] = c.dec_down(eu["C2_minus"], 12)
    out = {}
    for k in list(K):
        if k == "C2m_rat":
            continue
        out[k] = up(K[k])  # nokta = ust uc
    out["C2m"] = arb(K["C2m_rat"])
    out["f1"] = c.amax(ONE, out["ce"])
    out["f1"] = up(out["f1"])
    return out, K


# ============================================================ titiz 1-boyutlu sup: merkezli bicim (arb_series ile f, f')
def sup_cf(branches, a, b, tol, positive=False, max_iter=400000):
    """sup_{[a,b]} max_i f_i (positive: max(0, .)). f_i hem arb hem arb_series kabul eder.
    Aralik [x0,x1] icin ust sinir: min( f(X).ust , f(m).ust + |f'(X)|.ust * r ), X=[x0,x1], m orta, r yari genislik
    (ortalama deger teoremi). Doner (alt, ust): alt <= sup <= ust (titiz)."""
    def ubound(x0, x1):
        X = arb.union(x0, x1)
        m = (x0 + x1) / 2
        r = (x1 - x0) / 2
        best = None
        for f in branches:
            sr = f(arb_series([X, ONE], prec=2))
            u1 = sr[0].upper()
            u2 = (f(m).upper() + (abs(sr[1]) * r).upper())
            u = u1 if u1 < u2 else u2
            if not u.is_finite():
                u = u1 if u1.is_finite() else u2
            best = u if best is None or u > best else best
        if positive and best < 0:
            best = ZERO
        return best

    def lbound(x):
        best = None
        for f in branches:
            v = f(x).lower()
            best = v if best is None or v > best else best
        if positive and best < 0:
            best = ZERO
        return best

    lo = lbound(a)
    v = lbound(b)
    lo = v if v > lo else lo
    heap = [(-c.ub_key(ubound(a, b)), 0, a, b)]
    cnt = 1
    it = 0
    while heap:
        nu, _, x0, x1 = heap[0]
        ub = ubound(x0, x1)
        if ub <= lo + tol or it > max_iter:
            break
        heapq.heappop(heap)
        it += 1
        xm = (x0 + x1) / 2
        v = lbound(xm)
        lo = v if v > lo else lo
        for (u0, u1) in ((x0, xm), (xm, x1)):
            heapq.heappush(heap, (-c.ub_key(ubound(u0, u1)), cnt, u0, u1))
            cnt += 1
    hi = lo
    for h in heap:
        u = ubound(h[2], h[3])
        if not u.is_finite():
            raise RuntimeError("sup_cf: sonlu olmayan ust sinir")
        hi = u if u > hi else hi
    return lo, hi


# ============================================================ Lemma U (Rev. 1)
def lemma_U(lam, kap, kapm, n0D1, n0z, tol=arb(1e-12), detail=False):
    cbar = 2 * PI * lam / (kapm * kapm)
    cA = SQPI * n0D1 + S2P * N1
    cB = SP2 * N1
    lk = kap.log()
    LEP = (E + 2 / PI).log()
    bA = SQPI * n0D1 * (1 + lk) + S2P * (N1 * (lk + LEP) + N1 + n0D1 / E)
    bAz = SQPI * n0z + S2P * (N1 * LEP + N1 + n0z / E)
    EP1 = E + 1

    def bB(u, n):
        return SP2 * (N1 * (lk + (EP1 + u).log()) + N1 + n / E)

    def w4(u):  # (1+u^2)^{-1/4}
        return (1 + u * u).sqrt().rsqrt()

    def phi1(u):
        return (cA + cB * (1 + u)) * w4(u)

    def phi0z(u):
        return (bAz + (1 + u) * bB(u, n0z)) * w4(u)

    def phi0d(u):
        return (bA + (1 + u) * bB(u, n0D1)) * w4(u)

    m1lo, m1ub = sup_cf([phi1], ZERO, cbar, tol)
    m0lo, m0ub = sup_cf([phi0z, phi0d], ZERO, cbar, tol, positive=True)
    max1 = arb.union(m1lo, m1ub)
    max0 = arb.union(m0lo, m0ub)
    k1 = 1 / (1 + cbar * cbar).root(4)
    cz = k1 * (bAz + (1 + cbar) * c.pos(bB(cbar, n0z)))
    cd = k1 * (c.pos(bA) + (1 + cbar) * c.pos(bB(cbar, n0D1)))
    curve = c.amax(cz, cd)
    skl = (kap * lam).sqrt()
    a1 = skl * max1 / 2
    a0 = skl * c.amax(max0, curve)
    r = {"a1": a1, "a0": a0, "cbar": cbar, "cA": cA, "cB": cB, "bA": bA, "bAz": bAz, "max_phi1": max1,
         "max_phi0_plus": max0, "curve_entry": curve, "curve_zeta": cz, "curve_D1": cd}
    if detail:
        # kapali bicim (§5 adim 8) capraz kontrol
        D1 = (cA + cB) ** 2 - 8 * cB * cB
        if D1 > 0:
            um = ((cA + cB) - D1.sqrt()) / (2 * cB)
            uu = um if um < cbar else cbar
            closed = c.amax(phi1(uu), phi1(cbar))
            r["closed_form"] = {"Delta1": D1, "u_minus": um, "max": closed}
            ustar = uu if phi1(uu) > phi1(cbar) else cbar
        else:
            closed = phi1(cbar)
            r["closed_form"] = {"Delta1": D1, "max": closed}
            ustar = cbar
        f = 1 / (1 + ustar * ustar).root(4)
        r["phi1_split_at_argmax"] = {"u_star": ustar, "cA_part": f * cA, "cB_part": f * cB * (1 + ustar)}
        zlo, zub = sup_cf([phi0z], ZERO, cbar, tol, positive=True)
        dlo, dub = sup_cf([phi0d], ZERO, cbar, tol, positive=True)
        r["phi0_branch_max"] = {"zeta": arb.union(zlo, zub), "D1": arb.union(dlo, dub)}
        r["rho"] = a1 / (lam * kap.sqrt() / (2 * kapm))
        r["alpha_curve_endpoint"] = skl * phi1(cbar)
        r["alpha_segment_max"] = skl * max1
        r["beta_curve_entry"] = skl * curve
        r["beta_segment_entry"] = skl * max0
    return r


# ============================================================ sharp-nicelikler, dogrudan degerlendirme
def a_1n(n):
    return SQPI * n + S2P * (N1 * (E + 2 / PI).log() + N1 + n / E)


def z_1n(n):
    return SQPI * n + 2 * S2P * (N1 * (E + 2 / PI).log() + N1 + n / E)


def Jsh(Aq, P):
    return INV_S2PI * (Aq * (4 + 2 / E + P) + P * P / 2 + P / E + 2 / E)


def sharp(par, K, N, drop=frozenset()):
    """§9.1 tablosu, N'de. drop: silinecek terim adlari (pay raporu icin; sinir DEGIL)."""
    lam, kap, Ns = par["lam"], par["kap"], par["Ns"]
    kapm = kap - 1 / Ns.sqrt()
    n0D1, n0z = par["n0D1"], par["n0z"]
    n0v = c.amax(n0D1, n0z)
    a1, a0 = par["a1"], par["a0"]
    L = N.log()
    ll = L + lam.log()
    Lk = L / 2 + kap.log()
    lm = 1 + ll
    ln = 1 + L + (2 * kap * kap / PI).log()
    iNs = 1 / Ns.sqrt()
    Ash = L / 2 + (2 * PI * lam / kapm + iNs).log()
    Esh = L / 2 + (PI * lam / kapm + (E + 1) * iNs).log()
    Psh = L / 2 + (PI * lam / kapm + iNs).log()
    Lsh = L / 2 + ((E + 1) * kap + PI * lam / kapm).log()
    Pa = L / 2 + (2 * PI * lam / kap + iNs).log()
    w = 1 / (lam * Ns.sqrt()) + PI / kapm
    Th = Lk * ll / LOG2 + K["cTheta"] * Lk
    aJ = LOG3 + K["cL11"]
    cA = SQPI * n0D1 + S2P * N1
    cZ = SQPI * n0D1 + 2 * S2P * N1
    zv = z_1n(n0v)

    def Rsh(l):
        return K["f1"] + cZ * l + zv + Jsh(l + aJ, ZERO)

    sq = N.sqrt()
    N14 = N.root(4)
    N34 = N14 ** 3
    # s
    sig_br = kap.sqrt() * N14 * (Rsh(Lk) + ll + PI / 2 + Th)
    sig_J = (kap / lam + 2 * PI / kap).sqrt() / N14 * Jsh(Lk + aJ, Pa)
    sig_gap = kap / PI * sq * (1 + Lk / LOG2)
    sigS = sig_br + sig_J + Th + sig_gap
    s_terms = {"a1": a1, "a0/L": a0 / L, "sigma_S/(N^{3/4}L)": sigS / (N34 * L)}
    # i
    z0, d0, R1, ce = K["z0"], K["d0"], K["R1"], K["ce"]
    lB2 = L + (lam / 2).log()
    eA1 = (lam * N / 2).sqrt() * (4 / E + z0 * (3 * lB2 + 1 / E)) + 2 * arb(2).sqrt() * z0 / E \
        + d0 * (3 * lB2 + 1 / E) + 2 * d0 / E * (2 / (lam * N)).sqrt() + 2 + ce
    a1z = a_1n(n0z)
    XZ = 3 * a1z * K["c_8b"] / PI * (lam * N).sqrt() * (1 + Lk) \
        + 2 * K["c_half"] * lam / kapm.sqrt() * N34 * (N1 * Esh + N1 + n0z / E)
    h1 = R1 + w.sqrt() / N14 * Jsh(aJ, Psh)
    Xh = K["c_8b"] / PI * Ash * (1 + Lk) * (Th + h1)
    XT = K["c_8b"] / PI * Ash * kap * sq * (ll + K["cTheta"] * Lk)
    eI_parts = {"eps_A1": eA1, "lam_sqrtN_8kapm": lam * sq / (8 * kapm), "2X_Z": 2 * XZ, "2X_h": 2 * Xh, "2X_Theta": 2 * XT}
    eI = ZERO
    for k, v in eI_parts.items():
        if ("eps_I." + k) not in drop:
            eI += v
    i0 = lam / 2 * ((lam / (2 * kapm)).log() - 2 * GAMMA_E - arb(fmpq(1, 4))) + K["c_8b"] * kap * kap / PI ** 2
    i_terms = {"lam/4": lam / 4, "i0+/L": c.pos(i0) / L, "eps_I/(NL)": eI / (N * L)}
    # j
    ash = cA * Lk + a_1n(n0v)
    lsh = N1 * Lsh + N1 + n0v / E
    JZ = 2 * lam ** 2 * N ** 2 / PI * K["c_8b"] * (1 + Lk) * (ash + SQPI * lsh * Ash.sqrt()) ** 2
    hQ = Rsh(Lk) + ll + PI / 2 + w.sqrt() / N14 * Jsh(Lk + aJ, Psh) + 2 * Th
    JH = lam * N / 2 * K["c_8b"] * (1 + Lk) * hQ ** 2
    cTg = K["c_T"] ** 2 * K["c_g"]
    B1 = 4 * cTg / (kapm ** 2 * N) * (lam * N) ** 3 * ((-arb(2)).exp() * lm ** 3 + arb(fmpq(15, 8)) * lm ** 2 * (lm + 3))
    B2 = 2 * cTg * kap ** 4 * N ** 2 / PI ** 5 * (14 * ln ** 3 + 12 * ln ** 2 + 24 * ln + 24)
    den = N14 ** 5 * L * L.sqrt()
    j_terms = {"J_Z": 2 * JZ.sqrt() / den, "J_H": 2 * JH.sqrt() / den}
    b_terms = {"B_1": B1.sqrt() / den, "B_2": B2.sqrt() / den}

    def tot(terms, pre):
        t = ZERO
        for k, v in terms.items():
            if (pre + k) not in drop:
                t += v
        return t

    s_ = tot(s_terms, "s.")
    i_ = tot(i_terms, "i.")
    j_ = tot(j_terms, "j.")
    b_ = tot(b_terms, "b.")
    Kp = (s_ * i_.sqrt() + j_ + b_) ** 2
    forms = {"B1": L, "B2": lB2, "B3": ll, "B4": Lk, "B5": lm, "B6": ln, "B7": Ash, "B8": Esh, "B9": Psh,
             "B10": Lsh, "B11": Pa}
    return {"K": Kp, "s": s_, "i": i_, "j": j_, "b": b_, "s_terms": s_terms, "i_terms": i_terms,
            "j_terms": j_terms, "b_terms": b_terms, "eps_I_parts": eI_parts, "i0": i0, "sigma_S": sigS,
            "JZ": JZ, "JH": JH, "B1": B1, "B2": B2, "eps_I": eI, "forms": forms, "kapm": kapm, "w": w,
            "Q_vals": {"s": s_, "i": i_, "JZn": JZ / (N ** 2 * sq * L ** 3), "JHn": JH / (N ** 2 * sq * L ** 3),
                       "B1n": B1 / (N ** 2 * sq * L ** 3), "B2n": B2 / (N ** 2 * sq * L ** 3)}}


# ============================================================ F1, F3, eta_*, C
def F1(b):
    return 1 / (1 - 1 / b.sqrt())


def mb(b, lam):
    m1 = 4 / (b * b) * (-2 / (b * lam)).exp()
    m2 = 4 * (-2 / lam).exp()
    lo = m1.lower() if m1.lower() < m2.lower() else m2.lower()
    hi = m1.upper() if m1.upper() < m2.upper() else m2.upper()
    br = "4/b^2 e^{-2/(b lam)}" if m1.upper() < m2.lower() else ("4 e^{-2/lam}" if m2.upper() < m1.lower() else "belirsiz")
    return arb.union(lo, hi), br


def eta_star(Ns, C2m):
    g = 2 * arb(4).log() * Ns.sqrt() * Ns.log() + 4 * Ns.root(3) * Ns.log() ** 2
    return g / (2 * C2m * Ns)


B_GRID = [Fr(100 + j, 100) for j in range(1, 901)]
_bcache = {}


def best_b(lam_fr):
    if lam_fr in _bcache:
        return _bcache[lam_fr]
    lam = A(lam_fr)
    best = None
    for bf in B_GRID:
        b = A(bf)
        m, _ = mb(b, lam)
        v = (F1(b) / m).upper()
        if best is None or v < best[1]:
            best = (bf, v)
    _bcache[lam_fr] = best[0]
    return best[0]


def X0_term(Ns, X0):
    return Ns / (2 * X0.sqrt() * X0.log() ** 3)


def conditions_cheap(lam, kap, Ns, b, X0, C2m):
    kapm = kap - 1 / Ns.sqrt()
    eta = eta_star(Ns, C2m)
    cond = {
        "C1": bool(lam > 0 and kap > 0 and b > 1),
        "C2": bool(lam * Ns >= 4),
        "C3": bool(kap * Ns.sqrt() >= 2 and kapm > 0),
        "C4": bool(Ns >= E ** 3 and eta < 1),
        "C7": bool(X0 >= Ns),
    }
    return cond, eta, kapm


def eval_point(lam_fr, kap_fr, Ns_fr, K, n0, X0):
    lam, kap, Ns = A(lam_fr), A(kap_fr), A(Ns_fr)
    bf = best_b(lam_fr)
    b = A(bf)
    cond, eta, kapm = conditions_cheap(lam, kap, Ns, b, X0, K["C2m"])
    row = {"lam": lam_fr, "kap": kap_fr, "Ns": Ns_fr, "b": bf, "cond": cond, "ok": all(cond.values())}
    if not row["ok"]:
        return row
    U = lemma_U(lam, kap, kapm, n0["D1"], n0["z"])
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": U["a1"], "a0": U["a0"]}
    sh = sharp(par, K, Ns)
    Ei = all(v > 0 for v in sh["forms"].values())
    m, br = mb(b, lam)
    Cv = F1(b) * K["F2"] / ((1 - eta) ** 2) / m * sh["K"] + X0_term(Ns, X0)
    row.update({"Ei_ok": bool(Ei), "C": Cv, "K": sh["K"], "a1": U["a1"], "a0": U["a0"], "eta": eta,
                "finite": bool(Cv.is_finite())})
    return row


# ============================================================ (E*) : polinom acilimi (§12.1 Rev. 2) ve Lemma A7'
class Forms:
    def __init__(self):
        self.reg = []  # (name, s, c)  deger = s (L + c)
        self.by = {}

    def add(self, name, s, cc):
        self.reg.append((name, s, cc))
        self.by[name] = len(self.reg) - 1
        return len(self.reg) - 1

    def merge(self, name, parts, const):
        """parts: [(gamma, form_name)], const >= 0 -> tek afin bicim (X3)(c)."""
        s = ZERO
        num = arb(const)
        for g, fn in parts:
            _, si, ci = self.reg[self.by[fn]]
            s += g * si
            num += g * si * ci
        return self.add(name, s, num / s)


class Poly:
    def __init__(self, t=None):
        self.t = t or {}

    @staticmethod
    def const(x):
        return Poly({(Fr(0), ()): arb(x)})

    @staticmethod
    def Npow(e):
        return Poly({(Fr(e), ()): ONE})

    @staticmethod
    def F(fid, b=1):
        return Poly({(Fr(0), ((fid, Fr(b)),)): ONE})

    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t[k] + v if k in t else v
        return Poly(t)

    __radd__ = __add__

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = arb(o)
            return Poly({k: v * o for k, v in self.t.items()})
        t = {}
        for (e1, f1), v1 in self.t.items():
            for (e2, f2), v2 in o.t.items():
                d = dict(f1)
                for fid, b in f2:
                    d[fid] = d.get(fid, Fr(0)) + b
                key = (e1 + e2, tuple(sorted((k, b) for k, b in d.items() if b != 0)))
                t[key] = t[key] + v1 * v2 if key in t else v1 * v2
        return Poly(t)

    __rmul__ = __mul__

    def sq(self):
        return self * self

    def eval(self, forms, N):
        L = N.log()
        s = ZERO
        for (e, fs), g in self.t.items():
            v = g * (N ** A(e) if e != 0 else ONE)
            for fid, b in fs:
                _, si, ci = forms.reg[fid]
                base = si * (L + ci)
                v *= base ** A(b) if b.denominator != 1 else base ** int(b)
            s += v
        return s


def build_Q(par, K, fm):
    lam, kap, Ns = par["lam"], par["kap"], par["Ns"]
    kapm = kap - 1 / Ns.sqrt()
    n0D1, n0z = par["n0D1"], par["n0z"]
    n0v = c.amax(n0D1, n0z)
    iNs = 1 / Ns.sqrt()
    H = ONE / 2
    # taban bicimler B1..B11 (§12.3), normal bicim s (L + c)
    fm.add("B1", ONE, ZERO)
    fm.add("B2", ONE, (lam / 2).log())
    fm.add("B3", ONE, lam.log())
    fm.add("B4", H, 2 * kap.log())
    fm.add("B5", ONE, 1 + lam.log())
    fm.add("B6", ONE, 1 + (2 * kap * kap / PI).log())
    fm.add("B7", H, 2 * (2 * PI * lam / kapm + iNs).log())
    fm.add("B8", H, 2 * (PI * lam / kapm + (E + 1) * iNs).log())
    fm.add("B9", H, 2 * (PI * lam / kapm + iNs).log())
    fm.add("B10", H, 2 * ((E + 1) * kap + PI * lam / kapm).log())
    fm.add("B11", H, 2 * (2 * PI * lam / kap + iNs).log())
    aJ = LOG3 + K["cL11"]
    cZ = SQPI * n0D1 + 2 * S2P * N1
    cA = SQPI * n0D1 + S2P * N1
    zv = z_1n(n0v)
    cT = K["cTheta"]
    f42 = 4 + 2 / E
    # birlestirilmis bicimler M1..M19
    fm.merge("M1", [(1 / LOG2, "B4")], ONE)
    fm.merge("M2", [(ONE, "B4")], aJ)
    fm.merge("M3", [(ONE, "B11")], f42)
    fm.merge("M4", [(1 / E, "B11")], 2 / E)
    fm.merge("M5", [(cZ, "B4"), (INV_S2PI * f42, "M2"), (ONE, "B3"), (cT, "B4")],
             K["f1"] + zv + 2 / E * INV_S2PI + PI / 2)
    z0, d0 = K["z0"], K["d0"]
    fm.merge("M6", [(3 * z0, "B2")], z0 / E + 4 / E)
    fm.merge("M7", [(3 * d0, "B2")], d0 / E + 2 * arb(2).sqrt() * z0 / E + 2 + K["ce"])
    fm.merge("M8", [(ONE, "B4")], ONE)
    fm.merge("M9", [(N1, "B8")], N1 + n0z / E)
    fm.merge("M10", [(cT, "B4")], K["R1"])
    fm.merge("M11", [(aJ + 1 / E, "B9")], aJ * f42 + 2 / E)
    fm.merge("M12", [(ONE, "B3"), (cT, "B4")], ZERO)
    fm.merge("M13", [(cA, "B4")], a_1n(n0v))
    fm.merge("M14", [(N1, "B10")], N1 + n0v / E)
    fm.merge("M15", [(cZ, "B4"), (INV_S2PI * f42, "M2"), (ONE, "B3"), (2 * cT, "B4")],
             K["f1"] + zv + 2 / E * INV_S2PI + PI / 2)
    fm.merge("M16", [(ONE, "B9")], f42)
    fm.merge("M17", [(1 / E, "B9")], 2 / E)
    fm.merge("M18", [(ONE, "B5")], arb(3))
    fm.merge("M19", [(arb(24), "B6")], arb(24))
    F = lambda n, b=1: Poly.F(fm.by[n], b)  # noqa: E731
    Np = Poly.Npow
    LkLl = F("B4") * F("B3") * (1 / LOG2)
    # s^#
    br = F("M5") + LkLl
    JA_Pa = (F("M2") * F("M3") + F("B11", 2) * H + F("M4")) * INV_S2PI
    sig = kap.sqrt() * Np(Fr(1, 4)) * br + Np(Fr(-1, 4)) * (kap / lam + 2 * PI / kap).sqrt() * JA_Pa \
        + LkLl + F("B4") * cT + Np(Fr(1, 2)) * (kap / PI) * F("M1")
    Qs = Poly.const(par["a1"]) + F("B1", -1) * par["a0"] + sig * Np(Fr(-3, 4)) * F("B1", -1)
    # i^#
    eA1 = (lam / 2).sqrt() * Np(Fr(1, 2)) * F("M6") + F("M7") + (2 * d0 / E) * (2 / lam).sqrt() * Np(Fr(-1, 2))
    XZ = (3 * a_1n(n0z) * K["c_8b"] / PI) * lam.sqrt() * Np(Fr(1, 2)) * F("M8") \
        + (2 * K["c_half"] * lam / kapm.sqrt()) * Np(Fr(3, 4)) * F("M9")
    JaP = (F("M11") + F("B9", 2) * H) * INV_S2PI
    Xh = (K["c_8b"] / PI) * F("B7") * F("M8") * (LkLl + F("M10") + par["w"].sqrt() * Np(Fr(-1, 4)) * JaP)
    XT = (K["c_8b"] / PI * kap) * F("B7") * Np(Fr(1, 2)) * F("M12")
    eI = eA1 + (lam / (8 * kapm)) * Np(Fr(1, 2)) + (XZ + Xh + XT) * 2
    i0 = lam / 2 * ((lam / (2 * kapm)).log() - 2 * GAMMA_E - arb(fmpq(1, 4))) + K["c_8b"] * kap * kap / PI ** 2
    Qi = Poly.const(lam / 4) + F("B1", -1) * c.pos(i0) + eI * Np(-1) * F("B1", -1)
    # J_Z
    inner = F("M13") + F("M14") * F("B7", Fr(1, 2)) * SQPI
    QJZ = (2 * lam ** 2 / PI * K["c_8b"]) * F("M8") * inner.sq() * Np(Fr(-1, 2)) * F("B1", -3)
    # J_H
    JA_P = (F("M2") * F("M16") + F("B9", 2) * H + F("M17")) * INV_S2PI
    hQ = F("M15") + LkLl * 2 + par["w"].sqrt() * Np(Fr(-1, 4)) * JA_P
    QJH = (lam / 2 * K["c_8b"]) * F("M8") * hQ.sq() * Np(Fr(-3, 2)) * F("B1", -3)
    cTg = K["c_T"] ** 2 * K["c_g"]
    QB1 = (4 * cTg * lam ** 3 / kapm ** 2) * ((-arb(2)).exp() * F("B5", 3) + arb(fmpq(15, 8)) * F("B5", 2) * F("M18")) \
        * Np(Fr(-1, 2)) * F("B1", -3)
    QB2 = (2 * cTg * kap ** 4 / PI ** 5) * (F("B6", 3) * 14 + F("B6", 2) * 12 + F("M19")) * Np(Fr(-1, 2)) * F("B1", -3)
    return {"s": Qs, "i": Qi, "JZn": QJZ, "JHn": QJH, "B1n": QB1, "B2n": QB2}


def a7p_check(a, bc, L0, maxsplit=200000):
    """sup_{L>=L0} sum b/(L+c) <= a ? (Lemma A7'(1),(3)). bc: [(b arb, c arb)]. Doner (ok, L1, nsplit)."""
    posb = [(b, cc) for b, cc in bc if b > 0]
    if not posb:
        return (a >= 0), None, 0
    if not a > 0:
        return False, None, 0
    Bp = ZERO
    minc = None
    for b, cc in posb:
        Bp += b
        minc = cc if minc is None or cc.lower() < minc.lower() else minc
    L1 = up(Bp / a - minc) + 1
    if L1 < L0:
        L1 = L0 + 1
    # kuyruk: sum_{b>0} b/(L1+c) <= a
    tail = ZERO
    for b, cc in posb:
        tail += b / (L1 + cc)
    if not tail <= a:
        return False, L1, 0
    stack = [(L0, L1)]
    ns = 0
    while stack:
        x, y = stack.pop()
        g = ZERO
        for b, cc in bc:
            if b > 0:
                g += b / (x + cc)
            elif b < 0:
                g += b / (y + cc)
        if g <= a:
            continue
        ns += 1
        if ns > maxsplit or fl(y - x) < 1e-10:
            return False, L1, ns
        m = up((x + y) / 2)
        stack.append((x, m))
        stack.append((m, y))
    return True, L1, ns


def a7_check(a, bc, L0):
    s = ZERO
    for b, cc in bc:
        if b > 0:
            s += b / (L0 + cc)
    return bool(s <= a)


def monomials(Q, fm):
    out = []
    for (e, fs), g in Q.t.items():
        gam = g
        bc = []
        for fid, b in fs:
            _, si, ci = fm.reg[fid]
            gam = gam * (si ** A(b))
            bc.append((A(b), ci, fid))
        out.append({"gamma": gam, "a": -e, "bc": bc})
    return out


def check_Estar(Qs, fm, L0, used_forms):
    res = {"forms_positive": {}, "Q": {}}
    allok = True
    for fid in used_forms:
        name, s, cc = fm.reg[fid]
        ok = bool(s > 0 and (L0 + cc) > 0)
        res["forms_positive"][name] = ok
        allok &= ok
    for qn, Q in Qs.items():
        ms = monomials(Q, fm)
        nfail = 0
        nA7 = 0
        for m in ms:
            if not m["gamma"].lower() >= 0:
                nfail += 1
                continue
            ok, _, _ = a7p_check(A(m["a"]), [(b, cc) for b, cc, _ in m["bc"]], L0)
            m["A7p_ok"] = ok
            if not ok:
                nfail += 1
            if a7_check(A(m["a"]), [(b, cc) for b, cc, _ in m["bc"]], L0):
                nA7 += 1
        res["Q"][qn] = {"n_monomials": len(ms), "n_fail_A7prime": nfail, "n_ok_A7": nA7}
        allok &= (nfail == 0)
    res["all_ok"] = allok
    return res


def minimal_L(Qs, fm, used_forms, Lhi, which="A7p"):
    """En kucuk L0 (ikili arama, 1e-6): tum bicimler L0'da pozitif ve tum monomlar A7' (ya da A7) kosulunu saglar."""
    lo = max(fl(-fm.reg[f][2]) for f in used_forms) + 1e-9
    allm = []
    for Q in Qs.values():
        allm += monomials(Q, fm)

    def ok(L0f):
        L0 = A(Fr(L0f).limit_denominator(10 ** 12)) if isinstance(L0f, float) else L0f
        for f in used_forms:
            if not (L0 + fm.reg[f][2]) > 0:
                return False
        for m in allm:
            bc = [(b, cc) for b, cc, _ in m["bc"]]
            if which == "A7p":
                if not a7p_check(A(m["a"]), bc, L0)[0]:
                    return False
            else:
                if not a7_check(A(m["a"]), bc, L0):
                    return False
        return True

    hi = fl(Lhi)
    if not ok(hi):
        return None
    if ok(lo):
        return lo
    for _ in range(40):
        mid = (lo + hi) / 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


# ============================================================ izgaralar
def r4(x):
    return Fr(f"{x:.4g}")


def r2(x):
    return Fr(f"{x:.2g}")


def stage_grid(stage, center=None, Xmax=Fr(4 * 10 ** 18), smoke=False):
    if smoke:
        return [(Fr(1, 2), Fr(1, 2), Fr(10 ** 12)), (Fr(1, 2), Fr(1), Fr(10 ** 12)),
                (Fr(1), Fr(1, 2), Fr(10 ** 12)), (Fr(1), Fr(1), Fr(10 ** 12))]
    pts = []
    if stage == 1:
        lams = sorted(set(r4(2 ** (j / 2)) for j in range(-8, 11)))
        kaps = sorted(set(r4(2 ** (j / 2)) for j in range(-16, 11)))
        Nss = [Fr(10 ** k) for k in range(8, 19)] + [Fr(4 * 10 ** 18)]
    else:
        l1, k1, N1_ = center
        st, nst, rn = (8, 4, r2) if stage == 2 else (32, 16, r4)
        lams = sorted(set(r4(float(l1) * 2 ** (i / st)) for i in range(-4, 5)))
        kaps = sorted(set(r4(float(k1) * 2 ** (i / st)) for i in range(-4, 5)))
        Nss = sorted(set(x for x in (rn(float(N1_) * 10 ** (i / nst)) for i in range(-4, 5)) if Fr(10 ** 8) <= x <= Xmax))
    for la in lams:
        for ka in kaps:
            for N in Nss:
                pts.append((la, ka, N))
    return pts


# ============================================================ ana
def main():
    global PROG, T0
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default="results/_progress/4d_C.txt")
    ap.add_argument("--prime-cut", type=int, default=10 ** 8)
    ap.add_argument("--quad-n", type=int, default=200000)
    ap.add_argument("--quad-T", type=int, default=40)
    ap.add_argument("--gamma1m", type=int, default=14, help="4d-6 tanisi icin gamma_1^- (DOGRULANMADI; yalniz tani)")
    ap.add_argument("--n0-d1", default="10000000000000:20:1000")
    ap.add_argument("--n0-zeta-t1", type=int, default=20)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--seed", type=int, default=0, help="kullanilmiyor (deterministik)")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    PROG = args.progress
    T0 = time.time()
    c.PROGRESS_PATH = None
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    log(f"4d_C basladi {datetime.now().isoformat()} prec={ctx.prec} args={vars(args)}")
    X0 = A(Fr(4 * 10 ** 18))
    M = {"meta": {"experiment": "4d_C", "prec_bits": ctx.prec, "args": vars(args), "X0": "4e18",
                  "prereg": "prereg.md (bu klasor)", "defaults": "B-W (gamma_1 yok), g<=sqrt q, sigma=+1, (G) bolunmus, n_1=1/pi, y_0=1, t_0=x^{3/2}",
                  "rule": "her deger [alt, ust] (12 ondalik, disa yuvarlanmis); sabitler ust uclariyla nokta olarak girer"}}

    # ---- sabitler
    progress("sabitler (Euler carpimlari)", 0, 6)
    K, Kraw = constants(args, log)
    progress("n_0 yeniden dogrulama", 1, 6)
    q1, t1, xs = map(int, args.n0_d1.split(":"))
    n0r = n0_split(q1, t1, xs, args.n0_zeta_t1, arb(1e-6), log)
    n0 = {"D1": arb(n0r["n0D1_rat"]), "z": arb(n0r["n0z_rat"])}
    prev = {"n0D1": "372453/500000", "n0z": "3091053/500000"}
    M["n0"] = {"n0_D1_interval": iv2(n0r["n0D1"]), "n0_D1_used": str(n0r["n0D1_rat"]),
               "n0_D1_active_entry": n0r["D1_active"], "n0_D1_argmax_logq_t": n0r["D1_argmax"],
               "n0_D1_entries": {k: iv2(v) for k, v in n0r["D1_entries"].items()},
               "n0_D1_box_iter": n0r["D1_iter"], "n0_D1_nonfinite_forced_splits": n0r["D1_nonfinite"],
               "n0_zeta_interval": iv2(n0r["n0z"]), "n0_zeta_used": str(n0r["n0z_rat"]),
               "n0_zeta_entries": {"sup_0_t1": iv2(n0r["zeta_sup_0_t1"]), "tail_R_zeta_t1_plus": iv2(n0r["zeta_tail"])},
               "n0_vee_used": str(max(n0r["n0D1_rat"], n0r["n0z_rat"], key=lambda x: float(x.p) / float(x.q))),
               "lower_limit_D1_5/(7pi)+0.22737": iv2(n0r["lower_D1"]), "lower_limit_zeta_2N+zeta(e)": iv2(n0r["lower_zeta"]),
               "previous_run": prev, "matches_previous": {"n0D1": str(n0r["n0D1_rat"]) == prev["n0D1"],
                                                          "n0z": str(n0r["n0z_rat"]) == prev["n0z"]},
               "params": {"q1": q1, "t1": t1, "x_star": xs, "t1_zeta": args.n0_zeta_t1},
               "source": "lemmas_4c_part3.md §4R.2 Lemma G' (Rev. 1) parca 2, 3"}
    log("n0: " + json.dumps(M["n0"]))
    progress("kuadratur z0, J1(0)", 2, 6)
    qd = quad_constants(K["cL11"], args.quad_T, args.quad_n, args.gamma1m, log)
    qd_half = quad_constants(K["cL11"], args.quad_T, args.quad_n // 2, args.gamma1m, log)
    K["z0"] = up(qd["z0"])
    K["J10"] = up(qd["J10"])
    K["d0"] = K["f1"] + K["z0"] + 2 * K["J10"]
    K["R1"] = K["f1"] + K["z0"] + K["J10"]
    K["F2"] = 1 / (K["C2m"] ** 2)
    cons = {k: iv2(K[k]) for k in ("cTheta", "ce", "f1", "c_8b", "c_half", "c_T", "c_g", "cL11", "C2m", "F2",
                                     "z0", "J10", "d0", "R1")}
    cons["C2m_rational"] = str(Kraw["C2m_rat"])
    cons["note"] = "c_* sabitleri ust uclariyla (C2m alt rasyoneliyle) nokta; z0, J10 kuadratur kapsamasinin ust ucu"
    M["constants"] = cons
    dK4 = qd["dK4"]
    M["4d-6_z0_overcount"] = {"z0": iv2(qd["z0"]), "z0_quad_n_half": iv2(qd_half["z0"]), "J10": iv2(qd["J10"]),
                              "J10_quad_n_half": iv2(qd_half["J10"]),
                              "plateau_[0,e)_exact": iv2(qd["part0"]), "int_[e,gamma1m]": iv2(qd["I_e_g1"]),
                              "int_[gamma1m,T]": iv2(qd["I_g1_T"]), "tail_z_[T,inf)": iv2(qd["tail_z"]),
                              "gamma1_minus": args.gamma1m, "Delta_zeta_K4": iv2(dK4),
                              "share_of_z0": iv2(dK4 / qd["z0"]),
                              "note": "TANI: gamma_1 >= 14 projede birincil kaynaktan DOGRULANMADI; Delta yalniz tani, C'ye girmez (B-W varyanti kullanilir)"}
    log("4d-6: " + json.dumps(M["4d-6_z0_overcount"]))

    # ---- arama
    rows_all = []
    csvp = os.path.join(args.out, "grid.csv")
    csvf = open(csvp, "w", encoding="utf-8")
    csvf.write("stage,lam,kap,N_star,b,C1,C2,C3,C4,C7,Ei_ok,C_upper,K_upper,a1_upper,a0_upper,eta_upper\n")

    def run_stage(st, center=None):
        pts = stage_grid(st, center, smoke=args.smoke)
        log(f"asama {st}: {len(pts)} nokta")
        last = time.time()
        out = []
        for idx, (la, ka, Nn) in enumerate(pts):
            try:
                r = eval_point(la, ka, Nn, K, n0, X0)
            except Exception as ex:  # kayit: basarisiz nokta
                r = {"lam": la, "kap": ka, "Ns": Nn, "b": None, "cond": {}, "ok": False, "error": repr(ex)}
            r["stage"] = st
            out.append(r)
            cd = r.get("cond", {})
            csvf.write(",".join(str(x) for x in [st, la, ka, Nn, r.get("b"), cd.get("C1"), cd.get("C2"), cd.get("C3"),
                                                   cd.get("C4"), cd.get("C7"), r.get("Ei_ok"),
                                                   flu(r["C"]) if "C" in r and r["C"].is_finite() else "",
                                                   flu(r["K"]) if "K" in r and r["K"].is_finite() else "",
                                                   flu(r["a1"]) if "a1" in r else "", flu(r["a0"]) if "a0" in r else "",
                                                   flu(r["eta"]) if "eta" in r else ""]) + "\n")
            if time.time() - last > 30:
                progress(f"arama asama {st}", idx + 1, len(pts))
                last = time.time()
        csvf.flush()
        return out

    def feasible(rows):
        return [r for r in rows if r.get("ok") and r.get("Ei_ok") and r.get("finite")]

    def best(rows):
        f = feasible(rows)
        return min(f, key=lambda r: flu(r["C"])) if f else None

    progress("arama asama 1", 0, 1)
    R1 = run_stage(1)
    rows_all += R1
    b1 = best(R1)
    stage_best = {"1": None if b1 is None else [str(b1["lam"]), str(b1["kap"]), str(b1["Ns"]), flu(b1["C"])]}
    if not args.smoke and b1 is not None:
        R2 = run_stage(2, (b1["lam"], b1["kap"], b1["Ns"]))
        rows_all += R2
        b2 = best(R2 + [b1])
        stage_best["2"] = [str(b2["lam"]), str(b2["kap"]), str(b2["Ns"]), flu(b2["C"])]
        R3 = run_stage(3, (b2["lam"], b2["kap"], b2["Ns"]))
        rows_all += R3
        b3 = best(R3 + [b2])
        stage_best["3"] = [str(b3["lam"]), str(b3["kap"]), str(b3["Ns"]), flu(b3["C"])]
    csvf.close()
    log("asama en iyileri: " + json.dumps(stage_best))
    feas = sorted(feasible(rows_all), key=lambda r: flu(r["C"]))
    st1 = [r for r in rows_all if r["stage"] == 1]
    edge = None
    if b1 is not None and not args.smoke:
        lams1 = sorted(set(r["lam"] for r in st1)); kaps1 = sorted(set(r["kap"] for r in st1)); N1s = sorted(set(r["Ns"] for r in st1))
        edge = {"lam_edge": b1["lam"] in (lams1[0], lams1[-1]), "kap_edge": b1["kap"] in (kaps1[0], kaps1[-1]),
                "Ns_edge": b1["Ns"] in (N1s[0], N1s[-1])}
    M["search"] = {"n_points": len(rows_all), "n_feasible_cheap": len(feas), "stage_best": stage_best,
                   "stage1_best_on_grid_edge": edge, "grid_csv": "grid.csv",
                   "b_grid": "1 + j/100, j=1..900; b(lam) = argmin F1*F3 (ust uc)"}

    # ---- secim: artan C sirasiyla (E*) kontrolu
    progress("(E*) kontrolu / secim", 0, max(1, len(feas)))
    sel = None
    estar_tries = []
    for k, r in enumerate(feas[:200]):
        lam, kap, Ns = A(r["lam"]), A(r["kap"]), A(r["Ns"])
        par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": r["a1"], "a0": r["a0"],
               "w": 1 / (lam * Ns.sqrt()) + PI / (kap - 1 / Ns.sqrt())}
        fm = Forms()
        Qs = build_Q(par, K, fm)
        used = list(range(len(fm.reg)))
        es = check_Estar(Qs, fm, Ns.log(), used)
        estar_tries.append({"lam": str(r["lam"]), "kap": str(r["kap"]), "Ns": str(r["Ns"]), "C_upper": flu(r["C"]),
                            "Estar_ok": es["all_ok"]})
        log(f"(E*) deneme {k}: {estar_tries[-1]}")
        if es["all_ok"]:
            sel = (r, par, fm, Qs, es)
            break
    M["selection"] = {"Estar_checks_in_C_order": estar_tries}
    if sel is None:
        M["result"] = {"status": "basarisiz: (C1)-(C7)'yi saglayan nokta bulunamadi"}
        json.dump(M, open(os.path.join(args.out, "metrics.json"), "w", encoding="utf-8"), indent=2, ensure_ascii=False)
        progress("bitti", 1, 1, status="basarisiz: uygun nokta yok")
        return
    r, par, fm, Qs, es = sel
    lam, kap, Ns = par["lam"], par["kap"], par["Ns"]
    b = A(r["b"])
    progress("secilen nokta raporu", 0, 1)

    # ---- secilen nokta: tam rapor
    kapm = kap - 1 / Ns.sqrt()
    U = lemma_U(lam, kap, kapm, n0["D1"], n0["z"], detail=True)
    sh = sharp(par, K, Ns)
    m, mbr = mb(b, lam)
    eta = eta_star(Ns, K["C2m"])
    f1v, f3v = F1(b), 1 / m
    pref = f1v * K["F2"] / ((1 - eta) ** 2) * f3v
    x0t = X0_term(Ns, X0)
    Cv = pref * sh["K"] + x0t
    Crat = c.dec_up(Cv, 12)
    L_ = Ns.log()
    # Poly ile capraz kontrol
    polyvals = {qn: Q.eval(fm, Ns) for qn, Q in Qs.items()}
    cross = {qn: {"poly": iv2(polyvals[qn]), "direct": iv2(sh["Q_vals"][qn]),
                  "overlap": bool(polyvals[qn].overlaps(sh["Q_vals"][qn]))} for qn in Qs}
    # (E*) rapor: bicimler
    forms_rep = []
    for fid, (name, s, cc) in enumerate(fm.reg):
        forms_rep.append({"name": name, "s": iv2(s), "c": iv2(cc), "value_at_Lstar": iv2(s * (L_ + cc)),
                          "positive_at_Lstar": bool(s > 0 and (L_ + cc) > 0)})
    mono_rep = {}
    for qn, Q in Qs.items():
        lst = []
        for mm in monomials(Q, fm):
            ok, L1, nspl = a7p_check(A(mm["a"]), [(bb, cc) for bb, cc, _ in mm["bc"]], L_)
            lst.append({"gamma": iv2(mm["gamma"], 15), "a": str(mm["a"]),
                        "factors": [{"form": fm.reg[fid][0], "b": str(bb), "c": iv2(cc)} for bb, cc, fid in mm["bc"]],
                        "A7prime_ok": ok, "A7_ok": a7_check(A(mm["a"]), [(bb, cc) for bb, cc, _ in mm["bc"]], L_),
                        "L1_cert": None if L1 is None else str(c.exact_rat(L1.mid()))})
        mono_rep[qn] = lst
    with open(os.path.join(args.out, "estar_monomials.json"), "w", encoding="utf-8") as f:
        json.dump({"forms": forms_rep, "monomials": mono_rep}, f, indent=1, ensure_ascii=False)
    progress("en kucuk L_* (A7', A7)", 0, 1)
    used = list(range(len(fm.reg)))
    Lmin_A7p = minimal_L(Qs, fm, used, L_, "A7p")
    Lmin_A7 = minimal_L(Qs, fm, used, L_, "A7")

    # ---- pay raporlari (4d-10, 4d-15; <internal> 4b T1)
    def Kdrop(d):
        return sharp(par, K, Ns, drop=frozenset(d))["K"]

    def share(Kx):
        return 1 - Kx / sh["K"]

    def Cof(Kx):
        return pref * Kx + x0t

    shares = {}
    for nm in ["s.a0/L", "s.sigma_S/(N^{3/4}L)", "i.i0+/L", "i.eps_I/(NL)", "eps_I.eps_A1", "eps_I.lam_sqrtN_8kapm",
               "eps_I.2X_Z", "eps_I.2X_h", "eps_I.2X_Theta", "j.J_Z", "j.J_H", "b.B_1", "b.B_2"]:
        Kx = Kdrop([nm])
        shares[nm] = {"K_without": iv2(Kx), "share_of_K": iv2(share(Kx)), "share_of_C": iv2(1 - Cof(Kx) / Cv)}
    Kjb = Kdrop(["j.J_Z", "j.J_H", "b.B_1", "b.B_2"])
    shares["j+b (tum)"] = {"K_without": iv2(Kjb), "share_of_K": iv2(share(Kjb)), "share_of_C": iv2(1 - Cof(Kjb) / Cv)}
    Klead = U["a1"] ** 2 * lam / 4
    # (b) n0^zeta -> n0^{D1} her yerde
    Uz = lemma_U(lam, kap, kapm, n0["D1"], n0["D1"])
    parz = dict(par, n0z=n0["D1"], a0=Uz["a0"])
    Kz = sharp(parz, K, Ns)["K"]
    Ka0 = Kdrop(["s.a0/L"])
    M["result"] = {
        "status": "tam koşu",
        "selected_parameters": {"b": str(r["b"]), "lambda": str(r["lam"]), "kappa": str(r["kap"]), "N_star": str(r["Ns"]),
                                "X0": "4000000000000000000", "P": args.prime_cut, "t0": "x^{3/2}",
                                "q1_t1_xstar": [q1, t1, xs], "t1_zeta": args.n0_zeta_t1, "n1": "1/pi",
                                "n0_D1": str(n0r["n0D1_rat"]), "n0_zeta": str(n0r["n0z_rat"])},
        "C_interval": iv2(Cv), "C_rational_upper": str(Crat), "C_upper_decimal": flu(Cv),
        "target_C_le_1.27e4": bool(Cv.upper() <= arb(12700)),
        "k": 3, "X0_le_4e18": True,
        "nonvacuity_C_sqrtX0_logX0^3_lt_X0/2": bool(Cv * X0.sqrt() * X0.log() ** 3 < X0 / 2),
        "nonvacuity_ratio_C_sqrtX0_logX0^3_over_X0/2": iv2(Cv * X0.sqrt() * X0.log() ** 3 / (X0 / 2)),
        "F1": iv2(f1v), "F2": iv2(K["F2"]), "F3": iv2(f3v), "m_b": iv2(m), "m_b_active": mbr,
        "eta_star": iv2(eta), "one_minus_eta_inv_sq": iv2(1 / (1 - eta) ** 2),
        "prefactor_F1F2F3_over_(1-eta)^2": iv2(pref),
        "N_star_term": iv2(x0t), "main_term_prefactor_times_K": iv2(pref * sh["K"]),
        "K_plus_star": iv2(sh["K"]), "s_sharp": iv2(sh["s"]), "i_sharp": iv2(sh["i"]), "j_sharp": iv2(sh["j"]),
        "b_sharp": iv2(sh["b"]),
        "s_terms": {k: iv2(v) for k, v in sh["s_terms"].items()},
        "i_terms": {k: iv2(v) for k, v in sh["i_terms"].items()},
        "eps_I_parts": {k: iv2(v) for k, v in sh["eps_I_parts"].items()},
        "j_terms": {k: iv2(v) for k, v in sh["j_terms"].items()},
        "b_terms": {k: iv2(v) for k, v in sh["b_terms"].items()},
        "i0": iv2(sh["i0"]), "sigma_S_sharp": iv2(sh["sigma_S"]), "kappa_minus": iv2(kapm), "w_star": iv2(sh["w"]),
        "K_leading_a1^2_lam/4": iv2(Klead), "K_over_leading": iv2(sh["K"] / Klead),
    }
    M["lemma_U"] = {
        "a1": iv2(U["a1"]), "a0": iv2(U["a0"]), "rho": iv2(U["rho"]), "cbar": iv2(U["cbar"]), "c_A": iv2(U["cA"]),
        "c_B": iv2(U["cB"]), "b_A": iv2(U["bA"]), "b_A_zeta": iv2(U["bAz"]),
        "max_phi1": iv2(U["max_phi1"]),
        "max_phi1_closed_form": {k: iv2(v) for k, v in U["closed_form"].items()},
        "phi1_split_at_argmax": {k: iv2(v) for k, v in U["phi1_split_at_argmax"].items()},
        "max_phi0_plus": iv2(U["max_phi0_plus"]),
        "phi0_branch_max": {k: iv2(v) for k, v in U["phi0_branch_max"].items()},
        "phi0_active_branch": "zeta" if U["phi0_branch_max"]["zeta"] > U["phi0_branch_max"]["D1"] else (
            "D1" if U["phi0_branch_max"]["D1"] > U["phi0_branch_max"]["zeta"] else "belirsiz"),
        "curve_entry": iv2(U["curve_entry"]), "curve_zeta": iv2(U["curve_zeta"]), "curve_D1": iv2(U["curve_D1"]),
        "curve_active_branch": "zeta" if U["curve_zeta"] > U["curve_D1"] else ("D1" if U["curve_D1"] > U["curve_zeta"] else "belirsiz"),
        "a0_active_entry": "segment max phi0^+" if U["max_phi0_plus"] > U["curve_entry"] else (
            "curve" if U["curve_entry"] > U["max_phi0_plus"] else "belirsiz"),
        "Phi_bar": {"bound_a1_Lstar_plus_a0": iv2(U["a1"] * L_ + U["a0"]),
                    "alpha_curve_endpoint_(kl)^{1/2}phi1(cbar)": iv2(U["alpha_curve_endpoint"]),
                    "alpha_segment_max_(kl)^{1/2}max_phi1": iv2(U["alpha_segment_max"]),
                    "beta_curve_entry": iv2(U["beta_curve_entry"]), "beta_segment_entry": iv2(U["beta_segment_entry"]),
                    "note": "Lemma U (Rev. 1) egri/kesit girdileri; O1 (tam bolge sup) CALISTIRILMADI"},
        "source": "lemmas_4c_part3.md §5R",
    }
    M["4d-10"] = {"a0_over_Lstar": iv2(U["a0"] / L_), "share_a0_over_L_in_s_sharp": iv2(U["a0"] / L_ / sh["s"]),
                  "a0_with_n0zeta_to_n0D1": iv2(Uz["a0"]), "a0_minus_a0_n0zeta_to_n0D1": iv2(U["a0"] - Uz["a0"]),
                  "note": "a0|_{n0^zeta->n0^D1} TANI (n0^zeta > n0^D1 oldugundan gecerli sinir DEGIL)"}
    M["4d-15"] = {
        "K_a0": iv2(Ka0), "share_a0_in_K": iv2(share(Ka0)), "share_a0_in_C": iv2(1 - Cof(Ka0) / Cv),
        "K_zeta": iv2(Kz), "share_zeta_in_K": iv2(share(Kz)), "share_zeta_in_C": iv2(1 - Cof(Kz) / Cv),
        "lower_order_shares": shares,
        "note": "K^(a0), K^(zeta) TANI, sinir DEGIL; critic T-1: n0^zeta > n0^D1 => K^(zeta) <= K^+_* (pay >= 0). Pay = 1 - K(terim silinmis)/K^+_*.",
    }
    M["4d-14_Estar"] = {
        "L_star": iv2(L_), "all_ok": es["all_ok"], "forms": forms_rep, "per_Q": es["Q"],
        "minimal_admissible_L_star_A7prime": Lmin_A7p, "minimal_admissible_L_star_A7": Lmin_A7,
        "minimal_L_note": "secilen noktanin bicim sabitleri (c_j) sabit tutularak; ikili arama 40 adim",
        "option_B2_B8_B10": "taban bicimler B1-B11 ve birlesik M1-M19 dogrudan kontrol edildi",
        "poly_vs_direct": cross, "monomial_list_file": "estar_monomials.json",
        "rule": "§12.1 (Rev. 2) X1'->X3->X2->X4; Lemma A7' (§12.2 parca 3: [L*,L1] aralik bolme + kapali kuyruk)"}
    cond = {"C1": {"ok": bool(lam > 0 and kap > 0 and b > 1), "lambda": str(r["lam"]), "kappa": str(r["kap"]), "b": str(r["b"])},
            "C2": {"ok": bool(lam * Ns >= 4), "lambda_N_star": iv2(lam * Ns)},
            "C3": {"ok": bool(kap * Ns.sqrt() >= 2 and kapm > 0), "kappa_sqrtN": iv2(kap * Ns.sqrt()), "kappa_minus": iv2(kapm)},
            "C4": {"ok": bool(Ns >= E ** 3 and eta < 1), "eta_star": iv2(eta)},
            "C5": {"ok": bool(n0r["n0D1"].upper() <= arb(n0r["n0D1_rat"]) and n0r["n0z"].upper() <= arb(n0r["n0z_rat"])),
                   "n1": "1/pi", "n0_D1": str(n0r["n0D1_rat"]), "n0_zeta": str(n0r["n0z_rat"])},
            "C6": {"ok": es["all_ok"], "L_star": iv2(L_), "minimal_L_A7prime": Lmin_A7p},
            "C7": {"ok": bool(X0 >= Ns), "X0": "4e18", "N_star": str(r["Ns"])}}
    M["conditions_C1_C7"] = cond
    M["result"]["all_conditions_ok"] = all(v["ok"] for v in cond.values())
    with open(os.path.join(args.out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M, f, indent=2, ensure_ascii=False)
    log(f"SECILEN: {M['result']['selected_parameters']} C in {Cv} rasyonel ust {Crat}")
    progress("bitti", 1, 1, status="bitti")
    log(f"bitti {datetime.now().isoformat()} toplam {time.time()-T0:.1f}s")


if __name__ == "__main__":
    main()
