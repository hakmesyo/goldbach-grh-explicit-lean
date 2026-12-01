"""Faz 4d-on: P3/Lemma U'dan BAGIMSIZ ara sabitler, titiz aralik aritmetigi (python-flint / arb).

Calistirma (proje kokunden, proje sanal ortamiyla):
    <data>/venv/Scripts/python.exe -B code/numerics/constants_4d_pre.py \
        --prime-cut 100000000 --lambda-cut 100000000 --out results/4d_pre/<damga>

Deterministiktir (rastgelelik yok); --seed yalniz kayit icindir.

Her sabit [alt, ust] araligi olarak verilir; 'direction' alani makalede hangi ucun kullanilacagini soyler.
Formul kaynaklari (code/notes/...):
  c_8b, c_1/2, c_T, c_g   : lemmas_4c_part2.md Lemma A4(e) (+ lemmas_4b.md L8(b)); part3 §9.4 4d-11
  C_2^-                   : lemmas_4b.md P5(c) (C_2 normalizasyonu: definitions.md Surum 0.1); part3 §7.2 (ad)
  c_Theta                 : lemmas_4c_part1.md P3a(2); part3 §9.4 4d-2 (kuyruk <= 2 e^{-2^J})
  c_e, f_1                : lemmas_4c_part3.md §1 P3c*(6); part3 §9.4 4d-4
  c_Lambda, c_L11         : lemmas_4b.md L11; part3 §9.4 4d-3
  m_b, F1, F2, F3         : lemmas_4b.md P7 (m_b), part3 §9.2 kutusu; part3 §9.4 4d-13
  eta_*                   : part3 §9.2 (C4), g_P6 = lemmas_4b.md P6(c)
  n_0                     : lemmas_4c_part3.md §4 Lemma G' (2); D1 = BMOR Thm 1.1, D2 = Bellotti-Wong Thm 1.1
                            ikinci tahmin (literature.md Tur 8, K36/K47; part1 P3d birebir)
"""
import argparse
import heapq
import json
import math
import os
import sys
import time
from datetime import datetime

import numpy as np
from flint import arb, ctx, fmpq, fmpz

ctx.prec = 120

PI = arb.pi()
E = arb.const_e()
ONE = arb(1)
ZERO = arb(0)

PROGRESS_PATH = None
T_START = None


# ---------------------------------------------------------------- yardimcilar
def progress(stage, done, total, status="calisiyor"):
    if PROGRESS_PATH is None:
        return
    now = time.time()
    frac = done / total if total else 1.0
    eta = ""
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(T_START + (now - T_START) / frac).strftime("%Y-%m-%d %H:%M:%S")
    with open(PROGRESS_PATH, "w", encoding="utf-8") as f:
        f.write(
            f"deney: 4d_pre\nasama: {stage}\nbiten/toplam: {done}/{total} ({100*frac:.1f}%)\n"
            f"baslangic: {datetime.fromtimestamp(T_START).strftime('%Y-%m-%d %H:%M:%S')}\n"
            f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
            f"TAHMIN bitis (bu asama, gozlenen hiza gore): {eta}\ndurum: {status}\n"
        )


def q(s):
    """Ondalik dizgiden kesin rasyonel arb (D1/D2 sabitleri birebir)."""
    d = len(s.split(".")[1]) if "." in s else 0
    return arb(fmpq(int(s.replace(".", "")), 10 ** d))


def exact_rat(a):
    """arb uc noktasi (kesin ikili sayi) -> fmpq."""
    m, e = a.man_exp()
    return fmpq(m) * (fmpq(2) ** int(e)) if int(e) >= 0 else fmpq(m, fmpz(2) ** (-int(e)))


def dec_up(x, k=12):
    r = exact_rat(x.upper()) * fmpz(10) ** k
    return fmpq(-((-r.p) // r.q), fmpz(10) ** k)  # tavan


def dec_down(x, k=12):
    r = exact_rat(x.lower()) * fmpz(10) ** k
    return fmpq(r.p // r.q, fmpz(10) ** k)  # taban


def rec(x, direction, source, formula, k=12, extra=None):
    d = {
        "lower": str(dec_down(x, k)),
        "upper": str(dec_up(x, k)),
        "lower_decimal": f"{float(exact_rat(x.lower())):.15g}",
        "upper_decimal": f"{float(exact_rat(x.upper())):.15g}",
        "direction": direction,
        "source": source,
        "formula": formula,
        "note": "ara sabit, C degil",
    }
    if extra:
        d.update(extra)
    return d


NONFINITE = [0]  # sonlu olmayan (NaN/inf) degerlendirme sayaci


def pos(x):
    """max(0, x) icin kapsama. NaN/inf -> [0, +inf] (sessizce 0'a DUSMEZ)."""
    if not x.is_finite():
        NONFINITE[0] += 1
        return arb.union(ZERO, arb.pos_inf())
    lo, hi = x.lower(), x.upper()
    lo = lo if lo > 0 else ZERO
    hi = hi if hi > 0 else ZERO
    return arb.union(lo, hi)


def hull(a, b):
    return arb.union(a, b)


def amax(a, b):
    """max(a,b) icin kapsama."""
    lo = a.lower() if a.lower() > b.lower() else b.lower()
    hi = a.upper() if a.upper() > b.upper() else b.upper()
    return arb.union(lo, hi)


def iv(a, b):
    return arb.union(arb(a), arb(b))


# ---------------------------------------------------------------- asal elek
def sieve(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i :: 2 * i] = False
    return np.nonzero(s)[0]


# ---------------------------------------------------------------- Euler carpimlari ve c_Lambda
def euler_and_clambda(P, M, log):
    """P: asal kesimi (A4(e), P5(c)); M: c_Lambda kismi toplam siniri (L11)."""
    nmax = max(P, M)
    t0 = time.time()
    primes = sieve(nmax)
    log(f"elek: {len(primes)} asal <= {nmax} ({time.time()-t0:.1f} s)")
    prod8b = ONE
    prodh = ONE
    prodT = ONE
    prodg = ONE
    prodC2 = ONE
    cl = ZERO
    total = len(primes)
    last = time.time()
    for i, p in enumerate(primes.tolist()):
        a = arb(p)
        if p <= P:
            pm1 = a - 1
            prod8b *= 1 + 1 / (a * pm1)
            prodh *= 1 + 1 / (pm1 * a.sqrt())
            prodT *= 1 + (2 * a - 1) / (a * pm1 * pm1)
            prodg *= 1 + (4 * a - 3) / (a * pm1 * pm1)
            if p >= 3:
                prodC2 *= 1 - 1 / (pm1 * pm1)
        if p <= M:
            lp = a.log()
            pk = p
            while pk <= M:
                b = arb(pk)
                cl += lp / (b * b.sqrt())
                if pk > M // p:
                    break
                pk *= p
        if time.time() - last > 30:
            progress("Euler carpimlari / c_Lambda kismi toplam", i, total)
            last = time.time()
    progress("Euler carpimlari / c_Lambda kismi toplam", total, total)
    Pa = arb(P)
    out = {}
    out["c_8b"] = (Pa / (Pa - 1)) * prod8b
    out["c_half"] = (2 / (Pa - 1).sqrt()).exp() * prodh
    out["c_T"] = (2 / (Pa - 1)).exp() * prodT
    out["c_g"] = (4 / (Pa - 1)).exp() * prodg
    out["C2_minus"] = (1 - 1 / Pa) * prodC2
    out["prod_c8b_partial"] = prod8b
    out["prod_C2_partial"] = prodC2
    Ma = arb(M)
    out["c_Lambda_partial"] = cl
    out["c_Lambda_tail"] = 2 * (Ma.log() + 2) / Ma.sqrt()
    out["c_Lambda_upper"] = cl + out["c_Lambda_tail"]
    out["n_primes"] = total
    return out


def von_mangoldt_small(M):
    lam = [ZERO] * (M + 1)
    for p in sieve(M).tolist():
        pk = p
        while pk <= M:
            lam[pk] = arb(p).log()
            pk *= p
    return lam


# ---------------------------------------------------------------- Lemma G' (n_0)
N1 = 1 / PI  # n_1 = 1/pi
C22737 = q("0.22737")
C1567 = q("1.567")
FIVE7 = arb(fmpq(5, 7))
B_C1, B_C2, B_C3 = q("0.11200"), q("0.12567"), q("3.77417")
LOG2PIE = (2 * PI * E).log()


def Ecal(l):  # D1: 0.22737 l + 2 log(1+l) - 0.5
    return C22737 * l + 2 * (1 + l).log() - q("0.5")


def Bz(t):  # D2 ikinci tahmin (t >= e)
    return t / (2 * PI) * (t / (2 * PI * E)).log() + B_C1 * t.log() + B_C2 * t.log().log() + B_C3


NZ_E = pos(Bz(E))  # N^+_zeta(e)


def Nzeta(t):
    """N^+_zeta(t), t aralik (>=0)."""
    lo, hi = t.lower(), t.upper()
    if hi < E:
        return NZ_E
    if lo >= E:
        return pos(Bz(t))
    return hull(NZ_E, pos(Bz(iv(E.lower(), hi))))  # e'yi asan kisim: [e, hi] (alt uc e'yi icerecek sekilde)


def Nq(qq, t):
    """N^{+,+1}_q(t), qq >= 3 araligi, t >= 0 araligi.

    definitions.md Surum 1.4 (D1_used; Lean Cert/BoxN0.lean NplusD1): N+_q(t) = max(0, P_q(max(t, 5/7))) her ell
    icin. Eski "ell <= 1.567 ise 0" dali 2026-11-28'de kaldirildi (results/Nplus_update/20261128-003312).
    """
    lo, hi = t.lower(), t.upper()
    if hi < FIVE7:
        s = FIVE7
    elif lo >= FIVE7:
        s = t
    else:
        s = hull(FIVE7, hi)
    ell = (qq * (s + 2) / (2 * PI)).log()
    if not ell.is_finite():
        NONFINITE[0] += 1
        return arb.union(ZERO, arb.pos_inf())
    P = s / PI * (qq * s / (2 * PI * E)).log() + q("0.25") + Ecal(ell)
    return pos(P)


LOG3 = arb(3).log()


D1_ONLY = False  # tani modu: zeta parcasini dislar (n_0 icin GECERSIZ, yalniz D1 katkisinin sup'i)


def ub_key(x):
    """yigin anahtari: sonsuz/NaN ust uc -> cok buyuk."""
    u = x.upper()
    return float(exact_rat(u)) if u.is_finite() else 1e300


def r_box(y, t):
    """r(q,t) kapsamasi; y = log q araligi, t araligi."""
    qq = y.exp()
    G = y + (t + E).log()
    M = ZERO if D1_ONLY else 2 * Nzeta(t)
    if qq.upper() >= 3:
        qlo = qq.lower() if qq.lower() > 3 else arb(3)
        M = amax(M, Nq(hull(qlo, qq.upper()), t))
        if qq.lower() < 3 and not D1_ONLY:  # q<3 kismi: N_q = 0, M = max(2N_zeta, 0) zaten kapsandi (N_q >= 0)
            M = hull(M, 2 * Nzeta(t))
    return pos(M / G - N1 * t)


def r_point(yv, tv):
    """Nokta degeri (alt sinir icin): yv, tv kesin arb."""
    return r_box(yv, tv)


def sup_box(y1, t1, tol, log, max_iter=2_000_000):
    """sup r on [0,y1] x [0,t1] : dal-sinir. Dondurur (alt, ust, argmax)."""
    best_lo = ZERO
    best_pt = None

    def point_eval(ya, ta):
        nonlocal best_lo, best_pt
        v = r_point(ya, ta)
        if v.lower() > best_lo:
            best_lo = v.lower()
            best_pt = (float(exact_rat(ya.mid())), float(exact_rat(ta.mid())))

    y1f, t1f = float(exact_rat(y1.upper())), float(exact_rat(t1.upper()))
    # baslangic kutulari: kesin rasyonel ucler (y ust ucu y1'i kapsar)
    heap = []
    counter = 0

    def push(ya, yb, ta, tb):
        nonlocal counter
        ub = r_box(iv(ya, yb), iv(ta, tb)).upper()
        heapq.heappush(heap, (-ub_key(ub), counter, ya, yb, ta, tb, ub))
        counter += 1

    point_eval(ZERO, ZERO)
    push(arb(0), y1.upper(), arb(0), t1.upper())
    it = 0
    last = time.time()
    global_ub = None
    while heap:
        negub, _, ya, yb, ta, tb, ub = heapq.heappop(heap)
        global_ub = ub
        if ub <= best_lo + tol:
            heapq.heappush(heap, (negub, -1, ya, yb, ta, tb, ub))
            break
        it += 1
        if it > max_iter:
            heapq.heappush(heap, (negub, -1, ya, yb, ta, tb, ub))
            log(f"  UYARI: max_iter asildi; ust sinir mevcut kuyruk maksimumu")
            break
        ym = (ya + yb) / 2
        tm = (ta + tb) / 2
        point_eval(ym, tm)
        # olcekli kenar uzunlugu: y ve t'yi esit agirlikla bol
        if float(exact_rat((yb - ya).mid())) / max(y1f, 1e-300) >= float(exact_rat((tb - ta).mid())) / max(t1f, 1e-300):
            push(ya, ym, ta, tb)
            push(ym, yb, ta, tb)
        else:
            push(ya, yb, ta, tm)
            push(ya, yb, tm, tb)
        if time.time() - last > 30:
            progress("n0^K dal-sinir", it, max_iter)
            last = time.time()
    # kuyruktaki TUM kutularin ust sinirlarinin kesin maksimumu (float siralamasina guvenme)
    ub_final = global_ub
    for h in heap:
        if not h[6].is_finite():
            raise RuntimeError("sup_box: kuyrukta sonlu olmayan ust sinir")
        if h[6] > ub_final:
            ub_final = h[6]
    if best_lo > ub_final:
        ub_final = best_lo
    return best_lo, ub_final, best_pt, it


def sup_1d(f, a, b, tol, max_iter=200000):
    """sup f on [a,b] (f aralik fonksiyonu). Dondurur (alt, ust)."""
    best = f(a).lower()
    for x in (b,):
        v = f(x).lower()
        best = v if v > best else best
    heap = [(-ub_key(f(iv(a, b))), 0, a, b)]
    c = 1
    it = 0
    while heap:
        nu, _, x0, x1 = heap[0]
        ub = f(iv(x0, x1)).upper()
        if ub <= best + tol or it > max_iter:
            break
        heapq.heappop(heap)
        it += 1
        xm = (x0 + x1) / 2
        v = f(xm).lower()
        best = v if v > best else best
        for (u0, u1) in ((x0, xm), (xm, x1)):
            heapq.heappush(heap, (-ub_key(f(iv(u0, u1))), c, u0, u1))
            c += 1
    ub = best
    for h in heap:
        u = f(iv(h[2], h[3])).upper()
        if not u.is_finite():
            raise RuntimeError("sup_1d: sonlu olmayan ust sinir")
        if u > ub:
            ub = u
    return best, ub


def n0_config(q1, t1, xs, tol, log):
    """Lemma G'(2): n_0(q1,t1,x*) = max{n0K, tau_I, tau_I^zeta, tau_II, tau_II^zeta}."""
    q1a, t1a, xsa = arb(fmpq(q1)), arb(fmpq(t1)), arb(fmpq(xs))
    assert q1 >= 3 and t1 >= 3 and xs >= 1  # t1 >= e icin t1 >= 3 yeter
    y1 = q1a.log()
    t0 = time.time()
    lo, ub, pt, it = sup_box(y1, t1a, tol, log)
    log(f"  n0^K: [{float(exact_rat(lo)):.10f}, {float(exact_rat(ub)):.10f}], argmax~(log q, t)={pt}, iter={it}, {time.time()-t0:.1f}s")
    nK = arb.union(lo, ub)
    sub = t1a / PI * LOG2PIE

    def tauI_f(x):
        return pos(Ecal(x) + q("0.25") - sub) / x

    a_lo, a_ub = sup_1d(tauI_f, arb(1), xsa, tol)
    tauI1 = arb.union(a_lo, a_ub)
    tauI2 = C22737 + 2 * (1 + xsa).log() / xsa
    tauI = amax(tauI1, tauI2)
    Rz = -t1a / PI * LOG2PIE + 2 * B_C1 * t1a.log() + 2 * B_C2 * t1a.log().log() + 2 * B_C3
    tauIz = pos(Rz)
    x1 = (q1a * E).log()
    tauII = 5 / (7 * PI) + C22737 + 2 * (1 + x1).log() / x1

    def twoB(s):
        return 2 * pos(Bz(s))

    b_lo, b_ub = sup_1d(twoB, E.upper(), t1a, tol)  # [e, t1]; e ust ucu: B surekli, alt uc noktasi ayrica NZ_E ile
    nz = amax(2 * NZ_E, arb.union(b_lo, b_ub))
    nz = amax(nz, 2 * pos(Bz(E)))
    tauIIz = nz / x1
    entries = {"n0K": nK, "tau_I": tauI, "tau_I_zeta": tauIz, "tau_II": tauII, "tau_II_zeta": tauIIz}
    n0 = nK
    for v in entries.values():
        n0 = amax(n0, v)
    active = max(entries, key=lambda k: float(exact_rat(entries[k].upper())))
    lower_limit = 5 / (7 * PI) + C22737
    return n0, entries, active, lower_limit, pt, {"tau_I_first_entry": tauI1, "tau_I_second_entry": tauI2, "n_zeta_t1": nz, "x1": x1}


# ---------------------------------------------------------------- ana
def main():
    global PROGRESS_PATH, T_START
    ap = argparse.ArgumentParser()
    ap.add_argument("--prime-cut", type=int, default=10 ** 8, help="P: Euler carpimlari ve C2^- icin asal kesimi")
    ap.add_argument("--lambda-cut", type=int, default=10 ** 8, help="M: c_Lambda kismi toplam siniri (L11)")
    ap.add_argument("--ce-cut", type=int, default=80, help="M: c_e kismi toplam (P3c*(6))")
    ap.add_argument("--theta-J", type=int, default=8, help="J: c_Theta kismi toplam j<J")
    ap.add_argument("--n0-configs", default="3:10:100,100:20:1000", help="q1:t1:x* listesi (rasyonel)")
    ap.add_argument("--d1-diag", default="1000000000000:20", help="tani kutusu q_d:t_d")
    ap.add_argument("--n0-tol", type=float, default=1e-6)
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default="results/_progress/4d_pre.txt")
    ap.add_argument("--seed", type=int, default=0, help="kullanilmiyor (deterministik)")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    PROGRESS_PATH = args.progress
    T_START = time.time()
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s)
        logf.write(s + "\n")
        logf.flush()

    log(f"4d_pre basladi {datetime.now().isoformat()} prec={ctx.prec} args={vars(args)}")
    M = {"meta": {"experiment": "4d_pre", "prec_bits": ctx.prec, "args": vars(args),
                  "rule": "her sabit [alt, ust]; 'upper'/'lower' ondalik rasyonel (12 basamak) disa yuvarlanmis; ara sabitler, C degil",
                  "not_computed": ["C", "K^+_*", "a_1", "a_0", "rho", "i_0", "B_1^#", "B_2^#"]},
         "constants": {}}
    C = M["constants"]

    # c_Theta
    J = args.theta_J
    s = ZERO
    for j in range(J):
        s += (-arb(2) ** j).exp()
    tail = 2 * (-arb(2) ** J).exp()
    cth = arb.union(s.lower(), (s + tail).upper())
    C["c_Theta"] = rec(cth, "ust (P3a(2): c_Theta log p ust sinir)", "lemmas_4c_part1.md P3a(2); part3 §9.4 4d-2",
                       "sum_{j>=0} e^{-2^j}; kismi toplam j<J + kuyruk <= 2 e^{-2^J}", extra={"J": J})
    log(f"c_Theta in {cth}")

    # c_e, f_1
    Mce = args.ce_cut
    lam = von_mangoldt_small(Mce)
    ps = ZERO
    for n in range(2, Mce + 1):
        if lam[n] != 0:
            ps += lam[n] * (-arb(n)).exp()
    Ma = arb(Mce)
    ce = arb.union(ps.lower(), (ps + (-Ma).exp() * (Ma.log() + 1 / Ma)).upper())
    C["c_e"] = rec(ce, "iki yonlu kapsama (f_1 = max(1,c_e) icin ust)", "lemmas_4c_part3.md §1 P3c*(6)",
                   "sum Lambda(n) e^{-n}; kismi toplam n<=M + kuyruk e^{-M}(log M + 1/M)", extra={"M": Mce})
    f1 = amax(ONE, ce)
    C["f_1"] = rec(f1, "ust", "lemmas_4c_part3.md §1 P3c*", "max(1, c_e)")
    log(f"c_e in {ce}; f_1 in {f1}")

    # Euler carpimlari, C2^-, c_Lambda
    progress("Euler carpimlari / c_Lambda", 0, 1)
    t0 = time.time()
    eu = euler_and_clambda(args.prime_cut, args.lambda_cut, log)
    log(f"Euler/c_Lambda dongusu {time.time()-t0:.1f}s")
    P = args.prime_cut
    C["c_8b"] = rec(eu["c_8b"], "ust", "lemmas_4c_part2.md A4(e); lemmas_4b.md L8(b) adim 4",
                    "prod_p (1+1/(p(p-1))) <= P/(P-1) prod_{p<=P}(...)", extra={"P": P})
    C["c_half"] = rec(eu["c_half"], "ust", "lemmas_4c_part2.md A4(e)",
                      "prod_p (1+1/((p-1)sqrt p)) <= e^{2/sqrt(P-1)} prod_{p<=P}(...)", extra={"P": P})
    C["c_T"] = rec(eu["c_T"], "ust", "lemmas_4c_part2.md A4(e)",
                   "prod_p (1+(2p-1)/(p(p-1)^2)) <= e^{2/(P-1)} prod_{p<=P}(...)", extra={"P": P})
    C["c_g"] = rec(eu["c_g"], "ust", "lemmas_4c_part2.md A4(e)",
                   "prod_p (1+(4p-3)/(p(p-1)^2)) <= e^{4/(P-1)} prod_{p<=P}(...)", extra={"P": P})
    C2m = eu["C2_minus"]
    C2m_rat = dec_down(C2m, 12)  # kullanilacak rasyonel C_2^- (alt uctan asagi yuvarlanmis)
    C["C2_minus"] = rec(C2m, "alt (C_2^- <= C_2; 'lower' alani kullanilacak rasyonel C_2^-)", "lemmas_4b.md P5(c)",
                        "(1-1/P) prod_{3<=p<=P}(1-(p-1)^{-2})  [C_2 normalizasyonu, 2C_2 = 1.3203...]",
                        extra={"P": P, "rational_C2_minus": str(C2m_rat)})
    cL = eu["c_Lambda_upper"]
    Ml = args.lambda_cut
    C["c_Lambda"] = rec(arb.union(eu["c_Lambda_partial"].lower(), cL.upper()), "ust", "lemmas_4b.md L11",
                        "sum Lambda(n) n^{-3/2} <= sum_{n<=M} + 2(log M + 2)/sqrt M",
                        extra={"M": Ml, "partial_sum_lower": f"{float(exact_rat(eu['c_Lambda_partial'].lower())):.15g}",
                               "tail_bound_upper": f"{float(exact_rat(eu['c_Lambda_tail'].upper())):.15g}"})
    cL11 = arb.union(eu["c_Lambda_partial"].lower(), cL.upper()) + PI.log() + PI / 2 + arb(fmpq(76, 27))
    C["c_L11"] = rec(cL11, "ust", "lemmas_4b.md L11", "c_Lambda + log pi + pi/2 + 76/27")
    for k in ("c_8b", "c_half", "c_T", "c_g", "C2_minus", "c_Lambda", "c_L11"):
        log(f"{k}: [{C[k]['lower_decimal']}, {C[k]['upper_decimal']}]")

    # F2 = 1/(C2^-)^2 (rasyonel C2^- ile)
    C2r = arb(C2m_rat)
    F2 = 1 / (C2r * C2r)
    C["F2"] = rec(F2, "ust", "lemmas_4c_part3.md §9.2 kutusu (F2)", "1/(C_2^-)^2, C_2^- = rational_C2_minus")

    # m_b, F1, F3 izgarasi
    lam_grid = ["1/2", "1", "2", "3", "4", "6", "8", "10", "16", "32", "64"]
    b_grid = ["3/2", "2", "3", "4"]
    tab = []
    for bs in b_grid:
        b = arb(fmpq(*map(int, bs.split("/"))) if "/" in bs else fmpq(int(bs)))
        F1 = 1 / (1 - 1 / b.sqrt())
        for ls in lam_grid:
            lmb = arb(fmpq(*map(int, ls.split("/"))) if "/" in ls else fmpq(int(ls)))
            m1 = 4 / (b * b) * (-2 / (b * lmb)).exp()
            m2 = 4 * (-2 / lmb).exp()
            mb = m1 if m1.upper() < m2.lower() else (m2 if m2.upper() < m1.lower() else None)
            if mb is None:  # belirsiz siralama: min kapsamasi
                lo = m1.lower() if m1.lower() < m2.lower() else m2.lower()
                hi = m1.upper() if m1.upper() < m2.upper() else m2.upper()
                mb = arb.union(lo, hi)
            F3 = 1 / mb
            prod = F1 * F2 * F3
            tab.append({"b": bs, "lambda": ls,
                        "m_b": [str(dec_down(mb)), str(dec_up(mb))],
                        "F1": [str(dec_down(F1)), str(dec_up(F1))],
                        "F3": [str(dec_down(F3)), str(dec_up(F3))],
                        "F1F2F3": [str(dec_down(prod)), str(dec_up(prod))],
                        "active_in_min": "4/b^2 e^{-2/(b lambda)}" if mb.overlaps(m1) and not mb.overlaps(m2) else
                        ("4 e^{-2/lambda}" if mb.overlaps(m2) and not mb.overlaps(m1) else "esit/belirsiz")})
    M["grid_mb_F1_F3"] = {"source": "lemmas_4b.md P7 (m_b); lemmas_4c_part3.md §9.2 (F1 = 1/(1-b^{-1/2}), F3 = 1/m_b); F2 yukarida",
                          "direction": "m_b alt, F1/F3/F1F2F3 ust (dizinin 2. elemani)", "rows": tab,
                          "note": "ara sabit, C degil; F1F2F3 K^+_* ve (1-eta_*)^{-2} icermez"}
    b2 = arb(2)
    C["F1_b2"] = rec(1 / (1 - 1 / b2.sqrt()), "ust", "§9.2 F1 (b=2): 2+sqrt 2", "1/(1-2^{-1/2})")

    # eta_* izgarasi
    eta_rows = []
    for ex in (6, 8, 10, 12, 14, 16, 18):
        Ns = arb(10) ** ex
        g = 2 * arb(4).log() * Ns.sqrt() * Ns.log() + 4 * Ns.root(3) * Ns.log() ** 2
        eta = g / (2 * C2r * Ns)
        eta_rows.append({"N_star": f"1e{ex}", "eta_star": [str(dec_down(eta)), str(dec_up(eta))],
                         "one_minus_eta_inv_sq_upper": str(dec_up(1 / ((1 - eta) ** 2)))})
    M["grid_eta_star"] = {"source": "lemmas_4c_part3.md §9.2 (C4); g_P6 = lemmas_4b.md P6(c)",
                          "formula": "eta_* = g(N_*)/(2 C_2^- N_*), g(x)=2 log4 sqrt x log x + 4 x^{1/3} log^2 x",
                          "direction": "ust", "rows": eta_rows, "note": "ara sabit, C degil"}
    log("eta_* izgarasi: " + json.dumps(eta_rows))

    # n_0
    nres = []
    n0_rats = []
    for cfg in args.n0_configs.split(","):
        q1s, t1s, xss = cfg.split(":")
        log(f"n0 yapilandirmasi q1={q1s} t1={t1s} x*={xss}")
        t0 = time.time()
        n0, entries, active, ll, pt, aux = n0_config(int(q1s), int(t1s), int(xss), arb(args.n0_tol), log)
        n0_rat = dec_up(n0, 6)
        n0_rats.append(n0_rat)
        row = {"q1": q1s, "t1": t1s, "x_star": xss, "n0_interval": [str(dec_down(n0)), str(dec_up(n0))],
               "n0_rational_upper": str(n0_rat), "active_entry": active, "argmax_n0K_logq_t": pt,
               "entries": {k: [str(dec_down(v)), str(dec_up(v))] for k, v in entries.items()},
               "aux": {k: [str(dec_down(v)), str(dec_up(v))] for k, v in aux.items()},
               "lower_limit_5_over_7pi_plus_0.22737": [str(dec_down(ll)), str(dec_up(ll))],
               "seconds": round(time.time() - t0, 1)}
        nres.append(row)
        log(json.dumps(row))
    ibest = min(range(len(nres)), key=lambda i: float(n0_rats[i].p) / float(n0_rats[i].q))
    best = nres[ibest]
    # tani: yalniz D1 parcasi (q in [3, q_d], t in [0, t_d]); n_0 DEGIL
    global D1_ONLY
    D1_ONLY = True
    qd, td = args.d1_diag.split(":")
    lo, ub, pt, it = sup_box(arb(fmpq(int(qd))).log(), arb(fmpq(int(td))), arb(args.n0_tol), log)
    D1_ONLY = False
    diag = {"q_range": f"[1,{qd}] (q<3 katkisi 0)", "t_range": f"[0,{td}]",
            "sup_D1_ratio": [str(dec_down(lo)), str(dec_up(ub))], "argmax_logq_t": pt, "iter": it,
            "note": "TANI: sup [N_q^{+,+1} - n1 t G]^+/G, zeta parcasi haric; n_0 icin gecerli DEGIL"}
    log("D1-only tani: " + json.dumps(diag))
    M["n0"] = {"diagnostic_D1_only": diag, "source": "lemmas_4c_part3.md §4 Lemma G'(2); D1 = BMOR Thm 1.1, D2 = Bellotti-Wong Thm 1.1 ikinci tahmin (literature.md Tur 8)",
               "n1": "1/pi", "direction": "ust (n_0 >= sup r; her yapilandirma gecerli)",
               "configs": nres, "selected": best, "note": "ara sabit, C degil"}
    M["meta"]["nonfinite_evaluations_forced_split"] = NONFINITE[0]
    with open(os.path.join(args.out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M, f, indent=2, ensure_ascii=False)
    progress("bitti", 1, 1, status="bitti")
    log(f"bitti {datetime.now().isoformat()} toplam {time.time()-T_START:.1f}s")


if __name__ == "__main__":
    main()
