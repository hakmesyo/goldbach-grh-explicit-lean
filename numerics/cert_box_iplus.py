"""faz5_iplus Asama 1: (i+) Lemma 7.4 kutu sertifikasi ve Lean-sertifikali C ureticisi.

On kayit: results/faz5_iplus/<damga>/prereg.md (+ prereg_addendum.md, prereg_addendum2.md); hesaptan ONCE yazildi.
Not: code/notes/S1_iplus_lemma.md (§3, §5, §9).

Ne yapar (deterministik; --seed yalniz kayit icindir):
  1. Dondurulmus BoxLemmaU.lean'i (--base; sha256 freeze manifestiyle denetlenir) okur, rasyonel sabitlerini alir.
  2. Yeni rasyonel sabitleri (alt/ust sinirlar, log sinirlari) secer ve Lean'in norm_num ile denetleyecegi AYNI
     rasyonel esitsizlikleri fractions.Fraction ile kesin dogrular.
  3. A0I = ceil_d(a0_rig + tol) (prereg §3; once d=5, tol=1e-5; basarisizsa ya da D1 kutu sayisi > 600 ise
     1e-4/ceil_4, 1e-3/ceil_3). D1 dali icin [0, CBu] uzerinde kutular (dbox_le), zeta' dali icin kutular (zbox_le).
  4. Compose icin a0 <= A0I ile s ve K+_* kapsamalarini (Enc lemmalarinin kosullariyla) ve C ust sinirini R_new
     (ceil_12) hesaplar.
  5. --write verilirse code/lean altindaki BoxLemmaU.lean'i yazar (eski icerik + `import Goldbach.Cert.Enc` + (i+)
     bolumu) ve Compose.lean icin (i+) bolumu metnini --out altina compose_iplus_block.lean.txt olarak yazar.
  Cikti: --out/<cert_metrics.json> ve log.

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/numerics/cert_box_iplus.py \
      --out results/faz5_iplus/<damga>/cert --base <dondurulmus BoxLemmaU.lean> --seed 0 [--write]
"""
import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as F
from math import factorial

import mpmath as mp

mp.mp.dps = 60

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
FREEZE_MANIFEST = os.path.join(ROOT, 'results', 'freeze_lean_v8_1', '20261130-172855', 'sources_sha256.txt')
BOX_REL = 'code/lean/Goldbach/Cert/BoxLemmaU.lean'
SHARPB_REL = 'code/lean/Goldbach/Cert/SharpBounds.lean'
COMPOSE_REL = 'code/lean/Goldbach/Cert/Compose.lean'

PI_LO = F(314159265358979323846, 10 ** 20)
PI_HI = F(314159265358979323847, 10 ** 20)
E_LO = F(363916618873, 133877442384) - F(1, 10 ** 20)
E_HI = F(363916618873, 133877442384) + F(1, 10 ** 20)
KAP = F(3773, 10000)
LAM = F(667, 1250)
NSTAR = F(64670000000000)
N0D1 = F(372453, 500000)
N0Z = F(3091053, 500000)
T1 = F(1, 100000)
LOG2_LO = F(287209, 414355) - F(1, 10 ** 10)
LOG2_HI = F(287209, 414355) + F(1, 10 ** 10)
A0_RIG = F(816103605333, 250000000000)  # claims #380: results/S1_rigorous/20261130-165231 iplus.a0[1]
NLOG = 15


def sha256(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        h.update(f.read())
    return h.hexdigest()


def mpf(x):
    return mp.mpf(x.numerator) / x.denominator


def ceil_r(x, d):
    v = F(x) * 10 ** d
    return F(-((-v.numerator) // v.denominator), 10 ** d)


def floor_r(x, d):
    v = F(x) * 10 ** d
    return F(v.numerator // v.denominator, 10 ** d)


def lq(x):
    x = F(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def lqb(x):
    x = F(x)
    if x.denominator == 1:
        return f"{x.numerator}"
    return f"{x.numerator} / {x.denominator}"


def expLo(x, n, m):
    y = x / n
    return sum(y ** i / factorial(i) for i in range(m)) ** n


def logU(a, d=13):
    """U >= log a, a <= expLo(U, n, m)  [Lean log_le_of_le_expLo]."""
    v = mp.log(mpf(a))
    U = F(int(mp.ceil(v * 10 ** d)), 10 ** d) + F(1, 10 ** d)
    n = max(1, int(mp.ceil(U)))
    for m in range(4, 40):
        if a <= expLo(U, n, m):
            return U, n, m
    raise RuntimeError("logU")


def logser(x, n):
    return sum(x ** (i + 1) / (i + 1) for i in range(n))


def log_up_val(k, x, n=NLOG):
    """Lean log_le_up: k*(log2+) - sum + |x|^(n+1)/(1-|x|)"""
    ax = abs(x)
    assert ax < 1
    return k * LOG2_HI - logser(x, n) + ax ** (n + 1) / (1 - ax)


def log_lo_val(k, x, n=NLOG):
    ax = abs(x)
    assert ax < 1
    return k * LOG2_LO - logser(x, n) - ax ** (n + 1) / (1 - ax)


def parse_consts(text):
    C = {}
    for name in ['N1u', 'Eu', 'EIu', 'SPIu', 'S2Pu', 'SP2u', 'SKLu', 'LEPu', 'L2PEu', 'LKu', 'BAZu', 'CBu']:
        m = re.search(r'noncomputable def ' + name + r' : ℝ := (-?\d+) / (\d+)\n', text)
        assert m, name
        C[name] = F(int(m.group(1)), int(m.group(2)))
    return C


def r_lo(u0, d=15):
    v = mp.root(1 + mpf(u0) ** 2, 4)
    r = F(int(mp.floor(v * 10 ** d)), 10 ** d)
    while r ** 4 > 1 + u0 ** 2:
        r -= F(1, 10 ** d)
    assert r > 0
    return r


def sqrt_lo(x, d):
    s = F(int(mp.floor(mp.sqrt(mpf(x)) * 10 ** d)), 10 ** d)
    while s * s > x:
        s -= F(1, 10 ** d)
    return s


def sqrt_up(x, d):
    s = F(int(mp.ceil(mp.sqrt(mpf(x)) * 10 ** d)), 10 ** d)
    while s * s < x:
        s += F(1, 10 ** d)
    return s


# ---------------------------------------------------------------- constants
def new_constants(C):
    K = {}
    K['N1l'] = floor_r(1 / PI_HI, 17)
    assert K['N1l'] * PI_HI <= 1
    K['SPIl'] = sqrt_lo(PI_LO, 16)
    assert K['SPIl'] ** 2 <= PI_LO
    K['S2Pl'] = sqrt_lo(2 * K['N1l'], 16)
    assert K['S2Pl'] ** 2 <= 2 * K['N1l']
    K['SP2l'] = sqrt_lo(PI_LO / 2, 16)
    assert K['SP2l'] ** 2 <= PI_LO / 2
    # bAdN upper
    assert 1 + C['LKu'] >= 0 and C['LKu'] + C['LEPu'] >= 0
    bad = C['SPIu'] * N0D1 * (1 + C['LKu']) + C['S2Pu'] * (C['N1u'] * (C['LKu'] + C['LEPu']) + C['N1u']) + \
        C['SP2u'] * N0D1 * C['L2PEu']
    K['BADu'] = ceil_r(bad, 15)
    assert bad <= K['BADu'] and K['BADu'] >= 0
    # cbar lower
    K['CBl'] = floor_r(2 * PI_LO * LAM / KAP ** 2, 12)
    assert K['CBl'] <= 2 * PI_LO * LAM / KAP ** 2 and K['CBl'] > 0
    # L_* lower via log_ge_up (k = 46)
    xs = 1 - NSTAR / F(2) ** 46
    assert F(2) ** 46 * (1 - xs) <= NSTAR
    K['LS_x'] = xs
    K['LSlo'] = floor_r(log_lo_val(46, xs), 12)
    assert K['LSlo'] <= log_lo_val(46, xs)
    # log(e+1+c/t1) upper (k = 21)
    Q1 = C['Eu'] + 1 + C['CBu'] * 100000
    x1 = 1 - Q1 / F(2) ** 21
    K['LE1_x'] = x1
    K['LE1u'] = ceil_r(log_up_val(21, x1), 12)
    # log(e+1+c) upper (k = 5)
    Q2 = C['Eu'] + 1 + C['CBu']
    x2 = 1 - Q2 / F(32)
    K['LEC_x'] = x2
    K['LECu'] = ceil_r(log_up_val(5, x2), 12)
    # log(kap((e+1)t1 + c)) upper (k = 3)
    Q3 = KAP * ((C['Eu'] + 1) / 100000 + C['CBu'])
    x3 = 1 - Q3 / F(8)
    K['LBt1_x'] = x3
    K['LBt1u'] = ceil_r(log_up_val(3, x3), 12)
    K['ST1u'] = sqrt_up(T1, 18)
    assert K['ST1u'] ** 2 >= T1
    K['RTl'] = r_lo(K['CBl'] * 100000, 12)
    K['RCl'] = r_lo(K['CBl'], 15)
    return K


def scalar_checks(C, K, A0I):
    R = {}
    CAl = K['SPIl'] * N0D1 + K['S2Pl'] * K['N1l']
    R['beta_t1_upper'] = K['LE1u'] + 1 - K['LSlo'] / 2
    R['bAz_minus_cstar_upper'] = C['BAZu'] - K['LSlo'] / 2 * CAl
    BT1u = C['SP2u'] * C['N1u'] * (K['LBt1u'] + 1)
    R['Elow_scaled_upper'] = C['SKLu'] * (K['ST1u'] * (1 / K['RTl'])) * (
        C['SP2u'] * N0Z * (K['LE1u'] - 1) + (1 + C['CBu'] * 100000) * BT1u)
    R['Ehigh_scaled_upper'] = C['SKLu'] * (1 / K['RCl'] * (C['SP2u'] * N0Z * (K['LECu'] - 1)))
    ok = (R['beta_t1_upper'] < 0 and R['bAz_minus_cstar_upper'] < 0 and R['Elow_scaled_upper'] <= A0I
          and R['Ehigh_scaled_upper'] <= A0I and BT1u >= 0)
    return ok, R


# ---------------------------------------------------------------- boxes
def dnum(C, K, u1, a, La):
    ell = La + (C['Eu'] + 1 + u1) / a - 1
    return C['SKLu'] * (K['BADu'] + (1 + u1) * (C['SP2u'] * (C['N1u'] * (C['LKu'] + ell) + C['N1u'])) +
                        C['SP2u'] * N0D1 * (ell - 1)), ell


def znum(C, K, u0, u1, a, La):
    ell = La + (C['Eu'] + 1 + u1) / a - 1
    Fu = ell + 1 - K['LSlo'] / 2
    CAl = K['SPIl'] * N0D1 + K['S2Pl'] * K['N1l']
    val = C['BAZu'] - K['LSlo'] / 2 * CAl + (1 + u0) * (K['SP2l'] * K['N1l']) * Fu + C['SP2u'] * N0Z * (ell - 1)
    return val, Fu


def make_anchor(C, u1, d=6):
    x = C['Eu'] + 1 + u1
    a = floor_r(x, d)
    La, n, m = logU(a, 13)
    return (a, La, n, m)


def greedy(cb, ok_fn, maxboxes, log):
    boxes = []
    u0 = F(0)
    while u0 < cb:
        def ok(u1):
            return ok_fn(u0, u1)
        if ok(cb):
            u1 = cb
        else:
            lo, hi = u0, cb
            if not ok(u0 + F(1, 10 ** 10)):
                return None
            for _ in range(80):
                mid = floor_r((lo + hi) / 2, 10)
                if mid <= lo:
                    break
                if ok(mid):
                    lo = mid
                else:
                    hi = mid
            u1 = lo
        if u1 <= u0:
            return None
        boxes.append((u0, u1))
        u0 = u1
        if len(boxes) > maxboxes:
            return None
    return boxes


def d_boxes(C, K, A0I, log, maxboxes):
    cache = {}

    def anc(u1):
        if u1 not in cache:
            cache[u1] = make_anchor(C, u1)
        return cache[u1]

    def ok_fn(u0, u1):
        r = r_lo(u0)
        a, La, n, m = anc(u1)
        nb, ell = dnum(C, K, u1, a, La)
        return ell >= 1 and nb / r <= A0I

    bx = greedy(C['CBu'], ok_fn, maxboxes, log)
    if bx is None:
        return None
    out = []
    for (u0, u1) in bx:
        r = r_lo(u0)
        a, La, n, m = anc(u1)
        nb, ell = dnum(C, K, u1, a, La)
        assert r > 0 and r ** 4 <= 1 + u0 ** 2 and a <= expLo(La, n, m) and nb / r <= A0I
        out.append(dict(u0=u0, u1=u1, r=r, a=a, La=La, n=n, m=m, bound=nb / r))
    return out


def z_boxes(C, K, log):
    cache = {}

    def anc(u1):
        if u1 not in cache:
            cache[u1] = make_anchor(C, u1, 4)
        return cache[u1]

    def ok_fn(u0, u1):
        a, La, n, m = anc(u1)
        val, Fu = znum(C, K, u0, u1, a, La)
        return Fu <= 0 and val <= 0

    bx = greedy(C['CBu'], ok_fn, 600, log)
    assert bx is not None, 'zeta kutulari basarisiz'
    out = []
    for (u0, u1) in bx:
        a, La, n, m = anc(u1)
        val, Fu = znum(C, K, u0, u1, a, La)
        assert a <= expLo(La, n, m) and Fu <= 0 and val <= 0 and u0 >= 0
        out.append(dict(u0=u0, u1=u1, a=a, La=La, n=n, m=m, val=val))
    return out


# ---------------------------------------------------------------- Compose: s, K+, C
def parse_sharp(text):
    def enc(name, pat=None):
        m = re.search(r'theorem ' + re.escape(name) + r'[^\n]*?: Enc \([^\n]*?\) \((-?\d+(?: / \d+)?) : ℝ\) \((-?\d+(?: / \d+)?) : ℝ\) := by', text)
        assert m, name
        return F(m.group(1).replace(' ', '')), F(m.group(2).replace(' ', ''))
    D = {}
    for nm in ['enc_L', 'enc_N34', 'enc_b']:
        mm = re.search(r'theorem ' + nm + r' : Enc \S+ \((-?\d+(?: / \d+)?) : ℝ\) \((-?\d+(?: / \d+)?) : ℝ\) := by', text)
        assert mm, nm
        D[nm] = (F(mm.group(1).replace(' ', '')), F(mm.group(2).replace(' ', '')))
    for nm in ['enc_sigS', 'enc_i', 'enc_j']:
        mm = re.search(r'theorem ' + nm + r' \(I : Inputs\) \(hI : I.Bounds\) : Enc \(\S+ I\) \((-?\d+(?: / \d+)?) : ℝ\) \((-?\d+(?: / \d+)?) : ℝ\) := by', text)
        assert mm, nm
        D[nm] = (F(mm.group(1).replace(' ', '')), F(mm.group(2).replace(' ', '')))
    m = re.search(r'a1 : Enc I.a1 0 \((\d+) / (\d+) : ℝ\)', text)
    D['a1u'] = F(int(m.group(1)), int(m.group(2)))
    # literals used in the old enc_s / enc_Kp chains (copied verbatim)
    m = re.search(r'have h3 : Enc \(N34 \* L\) \((\d+ / \d+) : ℝ\) \((\d+ / \d+) : ℝ\)', text)
    D['N34L'] = (F(m.group(1).replace(' ', '')), F(m.group(2).replace(' ', '')))
    m = re.search(r'have h4 : Enc \(\(sigS I\) / \(N34 \* L\)\) \((\d+ / \d+) : ℝ\) \((\d+ / \d+) : ℝ\)', text)
    D['sigSdiv'] = (F(m.group(1).replace(' ', '')), F(m.group(2).replace(' ', '')))
    m = re.search(r'have h1 : Enc \(Real.sqrt \(i I\)\) \((\d+ / \d+) : ℝ\) \((\d+ / \d+) : ℝ\)', text)
    D['sqrt_i'] = (F(m.group(1).replace(' ', '')), F(m.group(2).replace(' ', '')))
    return D


def rnd_up(x, sig=18):
    if x == 0:
        return F(0)
    d = sig - len(str(abs(x.numerator) // x.denominator)) if abs(x) >= 1 else sig + 2
    return ceil_r(x, max(d, 0) if abs(x) >= 1 else 30)


def compose_numbers(D, A0I):
    Llo, Lhi = D['enc_L']
    S = {}
    h1u = A0I / Llo
    S['h1'] = (F(0), h1u)
    h2u = D['a1u'] + h1u
    S['h2'] = (F(0), h2u)
    S['h3'] = D['N34L']
    S['h4'] = D['sigSdiv']
    s_lo = S['h4'][0]
    s_up = h2u + S['h4'][1]
    S['s'] = (s_lo, s_up)
    # Kp chain
    sq = D['sqrt_i']
    k2 = (s_lo * sq[0], s_up * sq[1])
    k3 = (k2[0], k2[1] + D['enc_j'][1])
    k4 = (k3[0], k3[1] + D['enc_b'][1])
    k5 = (k4[0] ** 2, k4[1] ** 2)
    S['K2'], S['K3'], S['K4'], S['K5'] = k2, k3, k4, k5
    # C formula (Prototype.C_formula): F1*F2*(1/(1-eta)^2)*F3*K + Nt
    F1u = F(196646464807, 100000000000)
    F2u = F(250000000000000000, 108933754908314183)
    etau = F(72616701003281697, 7114802404439558140000)
    F3u = F(1000000000000, 94247443667)
    Ntu = F(161675000000000000, 785832864896626947)
    Cval = F1u * F2u * (1 / (1 - etau) ** 2) * F3u * k5[1] + Ntu
    S['C_exact_upper'] = Cval
    S['R_new'] = ceil_r(Cval, 12)
    # regression: old a0 bound 186/25 must reproduce the old K+ / C bound <= 4353201093663/10^12
    return S


def regression_old(D):
    S = compose_numbers(D, F(186, 25))
    return S


# ---------------------------------------------------------------- Lean text
def lean_box_block(C, K, A0I, dbx, zbx):
    L = []
    w = L.append
    w("")
    w("/-! ## (i+) Lemma 7.4 — new proof (definitions.md Sürüm 1.5/1.5a; `code/notes/S1_iplus_lemma.md` §3, §5, §9)")
    w("")
    w("**Generated section** — produced by `code/numerics/cert_box_iplus.py` (do not edit by hand); everything above")
    w("this section is the Sürüm 1.3 file, unchanged. With `ℓ(t) = max(L_*/2, −log(tκ))` (Lemma S′, `N ≥ N_*`):")
    w("`φ₀'(u) = w(u) max(U_ζ(u) − (L_*/2) φ̃(u), b_A + (1+u) b_B(u) + 𝔡_{n₀^{D1}}(u))` (`phi0I`),")
    w("curve entry `max(E_lo, E_hi, c_d)` (`curveI`), `t₁ = 1/100000`. Proved: the ζ′ branch is `≤ 0` on `[0, c̄_u]`")
    w(f"(`gZI_le`, {len(zbx)} boxes), the D1 branch is `≤ A0I` (`gD_le`, {len(dbx)} boxes), `β(t₁) < 0`, `b_A^ζ − c_* < 0`,")
    w(f"`(κλ)^{{1/2}} E_lo, (κλ)^{{1/2}} E_hi, (κλ)^{{1/2}} c_d ≤ A0I`; hence `a₀' ≤ A0I = {lqb(A0I)}`. -/")
    w("")
    w("/-- `t₁ = 1/100000` (proof constant, note §5). -/")
    w("noncomputable def t1U : ℝ := 1 / 100000")
    w("/-- `L_* = log N_*`. -/")
    w("noncomputable def LstarU : ℝ := log NstarU")
    w("/-- `c_A = √π n₀^{D1} + √(2/π) n₁`. -/")
    w("noncomputable def cAU : ℝ := sqrt π * n0D1 + sqrt (2 / π) * (1 / π)")
    w("/-- `c_B = √(π/2) n₁`. -/")
    w("noncomputable def cBU : ℝ := sqrt (π / 2) * (1 / π)")
    w("/-- `φ̃(u) = c_A + c_B (1+u)`. -/")
    w("noncomputable def phitU (u : ℝ) : ℝ := cAU + cBU * (1 + u)")
    w("/-- `U_ζ(u) = b_A^ζ + √(π/2)(1+u)(n₁ log(e+1+u) + n₁) + 𝔡_{n₀^ζ}(u)` (Lemma 6.5(d), ζ bound). -/")
    w("noncomputable def UzN (u : ℝ) : ℝ :=")
    w("  bAzN + sqrt (π / 2) * (1 + u) * (1 / π * log (exp 1 + 1 + u) + 1 / π) + dN n0Zeta u")
    w("/-- D1 numerator on the segment `t = 1`: `b_A + (1+u) b_B(u) + 𝔡_{n₀^{D1}}(u)`. -/")
    w("noncomputable def yN (u : ℝ) : ℝ := bAdN + (1 + u) * bBN u + dN n0D1 u")
    w("/-- `φ₀'(u)` (note §3.4). -/")
    w("noncomputable def phi0I (u : ℝ) : ℝ := w4 u * max (UzN u - LstarU / 2 * phitU u) (yN u)")
    w("/-- `c_* = (L_*/2) c_A`. -/")
    w("noncomputable def cstarU : ℝ := LstarU / 2 * cAU")
    w("/-- `β(t₁) = log(e+1+c̄/t₁) + 1 − L_*/2`. -/")
    w("noncomputable def betaT1 : ℝ := log (exp 1 + 1 + cbarU / t1U) + 1 - LstarU / 2")
    w("/-- `b_B(t₁, c̄/t₁) = c_B (log(κ((e+1)t₁ + c̄)) + 1)`. -/")
    w("noncomputable def bBt1 : ℝ := cBU * (log (kapU * ((exp 1 + 1) * t1U + cbarU)) + 1)")
    w("/-- `k(t₁) = √t₁ w(c̄/t₁)`. -/")
    w("noncomputable def kT1 : ℝ := sqrt t1U * w4 (cbarU / t1U)")
    w("/-- `E_lo` (note §3.5(b); `h(t₁) = k(t₁)(1 + c̄/t₁)`). -/")
    w("noncomputable def ElowU : ℝ :=")
    w("  kT1 * max 0 (bAzN - cstarU) + kT1 * dN n0Zeta (cbarU / t1U) + kT1 * (1 + cbarU / t1U) * max 0 bBt1")
    w("/-- `E_hi` (note §3.5(b)). -/")
    w("noncomputable def EhighU : ℝ :=")
    w("  w4 cbarU * max 0 (bAzN - cstarU) + w4 cbarU * dN n0Zeta cbarU + w4 cbarU * (1 + cbarU) * (cBU * max 0 betaT1)")
    w("/-- `c_d` (note §3.5(a)). -/")
    w("noncomputable def cdU : ℝ :=")
    w("  w4 cbarU * ((1 + cbarU) * max 0 (bBN cbarU) + (max 0 bAdN + dN n0D1 cbarU))")
    w("/-- The curve entry `a₀^{curve'} = max(E_lo, E_hi, c_d)` (without `(κλ)^{1/2}`). -/")
    w("noncomputable def curveI : ℝ := max (max ElowU EhighU) cdU")
    w("/-- The ζ′ branch on the segment: `U_ζ(u) − (L_*/2) φ̃(u)`. -/")
    w("noncomputable def gZI (u : ℝ) : ℝ := UzN u - LstarU / 2 * phitU u")
    w("/-- The D1 branch on the segment (with `[b_A]⁺`), times `(κλ)^{1/2}`. -/")
    w("noncomputable def gD (u : ℝ) : ℝ := sqrt (kapU * lamU) * (w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u))")
    w("")
    for nm in ['N1l', 'SPIl', 'S2Pl', 'SP2l', 'BADu', 'CBl', 'LSlo', 'LE1u', 'LECu', 'LBt1u', 'ST1u', 'RTl', 'RCl']:
        w(f"noncomputable def {nm} : ℝ := {lqb(K[nm])}")
    w(f"noncomputable def A0I : ℝ := {lqb(A0I)}")
    w("")
    w(TEMPLATE_A.replace('@LSX@', lq(K['LS_x'])).replace('@LE1X@', lq(K['LE1_x'])).replace('@LECX@', lq(K['LEC_x']))
      .replace('@LBX@', lq(K['LBt1_x'])).replace('@NLOG@', str(NLOG)))
    # anchors
    anchors = []
    for b in dbx + zbx:
        key = (b['a'], b['La'], b['n'], b['m'])
        if key not in anchors:
            anchors.append(key)
    for i, (a, La, n, m) in enumerate(anchors):
        w(f"theorem anchorI{i} : log {lq(a)} ≤ {lq(La)} := by")
        w(f"  apply log_le_of_le_expLo (by norm_num) (by norm_num) {n} {m} (by norm_num)")
        w("  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
        w("  norm_num")
        w("")
    # D boxes
    for i, b in enumerate(dbx):
        ai = anchors.index((b['a'], b['La'], b['n'], b['m']))
        w(f"theorem dboxI{i} : ∀ u, {lq(b['u0'])} ≤ u → u ≤ {lq(b['u1'])} → gD u ≤ A0I := by")
        w("  intro u h1 h2")
        w(f"  refine dbox_le (u0 := {lq(b['u0'])}) (u1 := {lq(b['u1'])}) (r := {lq(b['r'])})")
        w(f"    (a := {lq(b['a'])}) (La := {lq(b['La'])}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        w(f"    anchorI{ai} ?_ u h1 h2")
        w("  unfold SKLu BADu SP2u N1u LKu Eu n0D1 A0I; norm_num")
        w("")
    for i, b in enumerate(zbx):
        ai = anchors.index((b['a'], b['La'], b['n'], b['m']))
        w(f"theorem zboxI{i} : ∀ u, {lq(b['u0'])} ≤ u → u ≤ {lq(b['u1'])} → gZI u ≤ 0 := by")
        w("  intro u h1 h2")
        w(f"  refine zbox_le (u0 := {lq(b['u0'])}) (u1 := {lq(b['u1'])})")
        w(f"    (a := {lq(b['a'])}) (La := {lq(b['La'])}) (by norm_num) (by norm_num) anchorI{ai} ?_ ?_ u h1 h2")
        w("  · unfold Eu LSlo; norm_num")
        w("  · unfold BAZu LSlo SPIl n0D1 S2Pl N1l SP2l SP2u n0Zeta Eu; norm_num")
        w("")
    for (nm, fn, M, bx, pre) in [('cover_dI', 'gD', 'A0I', dbx, 'dboxI'), ('cover_zI', 'gZI', '0', zbx, 'zboxI')]:
        ends = ", ".join(lq(b['u1']) for b in bx)
        w(f"theorem {nm} : CoverOK {fn} {M} 0 [{ends}] := by")
        w("  simp only [CoverOK]")
        w("  exact ⟨" + ", ".join(f"{pre}{i}" for i in range(len(bx))) + ", trivial⟩")
        w("")
    for (thm, nm, fn, M, bx) in [('gD_le', 'cover_dI', 'gD', 'A0I', dbx), ('gZI_le', 'cover_zI', 'gZI', '0', zbx)]:
        rest = ", ".join(lq(b['u1']) for b in bx[1:])
        w(f"theorem {thm} {{u : ℝ}} (h0 : 0 ≤ u) (h1 : u ≤ CBu) : {fn} u ≤ {M} :=")
        w(f"  CoverOK.spec [{rest}] 0 {lq(bx[0]['u1'])}")
        w(f"    {nm} u h0 (le_of_le_of_eq h1 (by unfold CBu; rfl))")
        w("")
    w(TEMPLATE_B)
    return "\n".join(L), anchors


TEMPLATE_A = r"""/-! ### Rational enclosures for the (i+) section -/

theorem N1l_le : N1l ≤ 1 / π := by
  have h := pi_hi
  have hp := pi_pos
  rw [le_div_iff₀ hp]
  have h1 : N1l * π ≤ N1l * (314159265358979323847 / 100000000000000000000) :=
    mul_le_mul_of_nonneg_left h.le (by unfold N1l; norm_num)
  have h2 : N1l * (314159265358979323847 / 100000000000000000000 : ℝ) ≤ 1 := by unfold N1l; norm_num
  linarith

theorem SPIl_le : SPIl ≤ sqrt π := by
  apply Real.le_sqrt_of_sq_le
  have h := pi_lo
  have h2 : SPIl ^ 2 ≤ (314159265358979323846 / 100000000000000000000 : ℝ) := by unfold SPIl; norm_num
  linarith

theorem S2Pl_le : S2Pl ≤ sqrt (2 / π) := by
  apply Real.le_sqrt_of_sq_le
  have h := N1l_le
  have h2 : S2Pl ^ 2 ≤ 2 * N1l := by unfold S2Pl N1l; norm_num
  have e : 2 / π = 2 * (1 / π) := by ring
  rw [e]; linarith

theorem SP2l_le : SP2l ≤ sqrt (π / 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := pi_lo
  have h2 : SP2l ^ 2 ≤ (314159265358979323846 / 100000000000000000000 : ℝ) / 2 := by unfold SP2l; norm_num
  linarith

theorem cAU_nonneg : 0 ≤ cAU := by
  unfold cAU n0D1; have := pi_pos; positivity

theorem cBU_nonneg : 0 ≤ cBU := by
  unfold cBU; have := pi_pos; positivity

theorem cAU_ge : SPIl * n0D1 + S2Pl * N1l ≤ cAU := by
  have h1 := SPIl_le
  have h2 := S2Pl_le
  have h3 := N1l_le
  have hn : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num
  have a1 : SPIl * n0D1 ≤ sqrt π * n0D1 := mul_le_mul_of_nonneg_right h1 hn
  have a2 : S2Pl * N1l ≤ sqrt (2 / π) * (1 / π) :=
    mul_le_mul h2 h3 (by unfold N1l; norm_num) (Real.sqrt_nonneg _)
  unfold cAU; linarith

theorem cBU_ge : SP2l * N1l ≤ cBU := by
  have h1 := SP2l_le
  have h3 := N1l_le
  unfold cBU
  exact mul_le_mul h1 h3 (by unfold N1l; norm_num) (Real.sqrt_nonneg _)

theorem cBU_le : cBU ≤ SP2u * N1u := by
  have hpi := pi_pos
  unfold cBU
  exact mul_le_mul SP2u_ge N1u_ge (by positivity) (by unfold SP2u; norm_num)

theorem bAdN_le : bAdN ≤ BADu := by
  have hpi := pi_pos
  have h1 := SPIu_ge
  have h2 := S2Pu_ge
  have h3 := N1u_ge
  have h4 := LEPu_ge
  have h5 := SP2u_ge
  have h6 := L2PEu_ge
  have hl2 := L2PE_nonneg
  have hk := LKu_ge
  have hn : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num
  have hX1u : 0 ≤ 1 + LKu := by unfold LKu; norm_num
  have b1 : sqrt π * n0D1 * (1 + log kapU) ≤ SPIu * n0D1 * (1 + LKu) := by
    have s1 : sqrt π * n0D1 * (1 + log kapU) ≤ sqrt π * n0D1 * (1 + LKu) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hn)
    have s2 : sqrt π * n0D1 * (1 + LKu) ≤ SPIu * n0D1 * (1 + LKu) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hn) hX1u
    linarith
  have hX2u : 0 ≤ LKu + LEPu := by unfold LKu LEPu; norm_num
  have hn1 : 0 ≤ 1 / π := by positivity
  have b2a : 1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π ≤ N1u * (LKu + LEPu) + N1u := by
    have s1 : 1 / π * (log kapU + log (exp 1 + 2 / π)) ≤ 1 / π * (LKu + LEPu) :=
      mul_le_mul_of_nonneg_left (by linarith) hn1
    have s2 : 1 / π * (LKu + LEPu) ≤ N1u * (LKu + LEPu) := mul_le_mul_of_nonneg_right h3 hX2u
    linarith
  have hY0 : 0 ≤ N1u * (LKu + LEPu) + N1u := by unfold N1u LKu LEPu; norm_num
  have b2 : sqrt (2 / π) * (1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π) ≤
      S2Pu * (N1u * (LKu + LEPu) + N1u) := by
    have s1 := mul_le_mul_of_nonneg_left b2a (Real.sqrt_nonneg (2 / π))
    have s2 : sqrt (2 / π) * (N1u * (LKu + LEPu) + N1u) ≤ S2Pu * (N1u * (LKu + LEPu) + N1u) :=
      mul_le_mul_of_nonneg_right h2 hY0
    linarith
  have b3 : sqrt (π / 2) * n0D1 * log (1 + 2 / (π * exp 1)) ≤ SP2u * n0D1 * L2PEu :=
    mul_le_mul (mul_le_mul_of_nonneg_right h5 hn) h6 hl2 (by unfold SP2u n0D1; norm_num)
  have b4 : SPIu * n0D1 * (1 + LKu) + S2Pu * (N1u * (LKu + LEPu) + N1u) + SP2u * n0D1 * L2PEu ≤ BADu := by
    unfold SPIu n0D1 LKu S2Pu N1u LEPu SP2u L2PEu BADu; norm_num
  unfold bAdN; linarith

theorem maxbAd_le : max 0 bAdN ≤ BADu :=
  max_le (by unfold BADu; norm_num) bAdN_le

theorem cbarU_nonneg : 0 ≤ cbarU := by
  unfold cbarU lamU; have := pi_pos; positivity

theorem CBl_le : CBl ≤ cbarU := by
  have hs : (3 : ℝ) < sqrt NstarU := (Real.lt_sqrt (by norm_num)).2 (by unfold NstarU; norm_num)
  have hkm0 : 0 < kapmU := by
    unfold kapmU
    have : 1 / sqrt NstarU < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hs
    unfold kapU; linarith
  have hkm1 : kapmU ≤ kapU := by
    unfold kapmU
    have : 0 ≤ 1 / sqrt NstarU := by positivity
    linarith
  have hsq : kapmU ^ 2 ≤ kapU ^ 2 := pow_le_pow_left₀ hkm0.le hkm1 2
  have hpi := pi_lo
  have hpi0 := pi_pos
  unfold cbarU
  calc CBl ≤ 2 * (314159265358979323846 / 100000000000000000000) * lamU / kapU ^ 2 := by
        unfold CBl lamU kapU; norm_num
    _ ≤ 2 * π * lamU / kapU ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by unfold kapU; positivity)
        unfold lamU; nlinarith
    _ ≤ 2 * π * lamU / kapmU ^ 2 :=
        div_le_div_of_nonneg_left (by unfold lamU; positivity) (pow_pos hkm0 2) hsq

theorem w4_le_of {u u0 r : ℝ} (h0 : 0 ≤ u0) (hu : u0 ≤ u) (hr : 0 < r) (hr4 : r ^ 4 ≤ 1 + u0 ^ 2) :
    w4 u ≤ 1 / r := by
  unfold w4
  apply one_div_le_one_div_of_le hr
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hsq : u0 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h0 hu 2
  calc (r ^ 2) ^ 2 = r ^ 4 := by ring
    _ ≤ 1 + u0 ^ 2 := hr4
    _ ≤ 1 + u ^ 2 := by linarith

/-! ### Logarithms: `L_*`, `log(e+1+c̄/t₁)`, `log(e+1+c̄)`, `log(κ((e+1)t₁+c̄))` -/

/-- `L_* = log N_* ≥ LSlo` (the `L_*` enclosure). -/
theorem LSlo_le : LSlo ≤ LstarU := by
  unfold LstarU
  exact log_ge_up (x := @LSX@) 46 @NLOG@ (by norm_num) (by unfold NstarU; norm_num)
    (by unfold LSlo; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

theorem t1U_pos : 0 < t1U := by unfold t1U; norm_num

theorem cbar_div_t1 : cbarU / t1U = cbarU * 100000 := by unfold t1U; ring

/-- `log(e+1+c̄/t₁) ≤ LE1u`. -/
theorem log_e1_cbar_t1_le : log (exp 1 + 1 + cbarU / t1U) ≤ LE1u := by
  have he := Eu_ge
  have hc := cbar_le
  have hc0 := cbarU_nonneg
  have he0 := exp_pos 1
  have hq0 : 0 < exp 1 + 1 + cbarU / t1U := by rw [cbar_div_t1]; linarith
  have hq : exp 1 + 1 + cbarU / t1U ≤ Eu + 1 + CBu * 100000 := by rw [cbar_div_t1]; linarith
  exact log_le_up (x := @LE1X@) 21 @NLOG@ (by norm_num) hq0 (hq.trans (by unfold Eu CBu; norm_num))
    (by unfold LE1u; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- `log(e+1+c̄) ≤ LECu`. -/
theorem log_e1_cbar_le : log (exp 1 + 1 + cbarU) ≤ LECu := by
  have he := Eu_ge
  have hc := cbar_le
  have hc0 := cbarU_nonneg
  have he0 := exp_pos 1
  have hq0 : 0 < exp 1 + 1 + cbarU := by linarith
  have hq : exp 1 + 1 + cbarU ≤ Eu + 1 + CBu := by linarith
  exact log_le_up (x := @LECX@) 5 @NLOG@ (by norm_num) hq0 (hq.trans (by unfold Eu CBu; norm_num))
    (by unfold LECu; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- `log(κ((e+1)t₁ + c̄)) ≤ LBt1u`. -/
theorem log_bt1_le : log (kapU * ((exp 1 + 1) * t1U + cbarU)) ≤ LBt1u := by
  have he := Eu_ge
  have hc := cbar_le
  have hc0 := cbarU_nonneg
  have he0 := exp_pos 1
  have hk : (0 : ℝ) < kapU := by unfold kapU; norm_num
  have ht := t1U_pos
  have hin0 : 0 < (exp 1 + 1) * t1U + cbarU := by
    have : 0 < (exp 1 + 1) * t1U := mul_pos (by linarith) ht
    linarith
  have hq0 : 0 < kapU * ((exp 1 + 1) * t1U + cbarU) := mul_pos hk hin0
  have hin : (exp 1 + 1) * t1U + cbarU ≤ (Eu + 1) / 100000 + CBu := by unfold t1U; linarith
  have hq : kapU * ((exp 1 + 1) * t1U + cbarU) ≤ kapU * ((Eu + 1) / 100000 + CBu) :=
    mul_le_mul_of_nonneg_left hin hk.le
  exact log_le_up (x := @LBX@) 3 @NLOG@ (by norm_num) hq0 (hq.trans (by unfold kapU Eu CBu; norm_num))
    (by unfold LBt1u; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- `β(t₁) < 0`. -/
theorem betaT1_neg : betaT1 < 0 := by
  have h1 := log_e1_cbar_t1_le
  have h2 := LSlo_le
  have h3 : LE1u + 1 - LSlo / 2 < 0 := by unfold LE1u LSlo; norm_num
  unfold betaT1; linarith

/-- `b_A^ζ − c_* < 0`. -/
theorem bAz_sub_cstar_neg : bAzN - cstarU < 0 := by
  have h1 := bAzN_le
  have h2 := LSlo_le
  have h3 := cAU_ge
  have hc0 : 0 ≤ SPIl * n0D1 + S2Pl * N1l := by unfold SPIl n0D1 S2Pl N1l; norm_num
  have hL0 : 0 ≤ LSlo / 2 := by unfold LSlo; norm_num
  have h4 : LSlo / 2 * (SPIl * n0D1 + S2Pl * N1l) ≤ LstarU / 2 * cAU :=
    mul_le_mul (by linarith) h3 hc0 (by linarith)
  have h5 : BAZu - LSlo / 2 * (SPIl * n0D1 + S2Pl * N1l) < 0 := by
    unfold BAZu LSlo SPIl n0D1 S2Pl N1l; norm_num
  unfold cstarU; linarith

/-! ### Curve entries -/

theorem kT1_nonneg : 0 ≤ kT1 := by
  unfold kT1; exact mul_nonneg (Real.sqrt_nonneg _) (w4_pos _).le

/-- `(κλ)^{1/2} E_lo ≤ A0I`. -/
theorem ElowU_le : sqrt (kapU * lamU) * ElowU ≤ A0I := by
  have hc0 := cbarU_nonneg
  have ht := t1U_pos
  have hz : max 0 (bAzN - cstarU) = 0 := max_eq_left bAz_sub_cstar_neg.le
  have e : ElowU = kT1 * (dN n0Zeta (cbarU / t1U) + (1 + cbarU / t1U) * max 0 bBt1) := by
    unfold ElowU; rw [hz]; ring
  have hv0 : 0 ≤ cbarU / t1U := div_nonneg hc0 ht.le
  -- `k(t₁) ≤ ST1u / RTl`
  have hs : sqrt t1U ≤ ST1u := (Real.sqrt_le_left (by unfold ST1u; norm_num)).2 (by unfold t1U ST1u; norm_num)
  have hcl : CBl * 100000 ≤ cbarU / t1U := by rw [cbar_div_t1]; linarith [CBl_le]
  have hw : w4 (cbarU / t1U) ≤ 1 / RTl :=
    w4_le_of (by unfold CBl; norm_num) hcl (by unfold RTl; norm_num) (by unfold RTl CBl; norm_num)
  have hk : kT1 ≤ ST1u * (1 / RTl) := by
    unfold kT1
    exact mul_le_mul hs hw (w4_pos _).le (by unfold ST1u; norm_num)
  -- the bracket
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hlog := log_e1_cbar_t1_le
  have he := exp_pos 1
  have hlog1 : 1 ≤ log (exp 1 + 1 + cbarU / t1U) := by
    have h := log_le_log he (by linarith : exp 1 ≤ exp 1 + 1 + cbarU / t1U)
    rwa [log_exp] at h
  have hd : dN n0Zeta (cbarU / t1U) ≤ SP2u * n0Zeta * (LE1u - 1) := by
    rw [dN_eq n0Zeta hv0]
    have s1 : sqrt (π / 2) * n0Zeta ≤ SP2u * n0Zeta := mul_le_mul_of_nonneg_right SP2u_ge hn
    have s0 : 0 ≤ SP2u * n0Zeta := by unfold SP2u n0Zeta; norm_num
    calc sqrt (π / 2) * n0Zeta * (log (exp 1 + 1 + cbarU / t1U) - 1)
        ≤ SP2u * n0Zeta * (log (exp 1 + 1 + cbarU / t1U) - 1) := mul_le_mul_of_nonneg_right s1 (by linarith)
      _ ≤ SP2u * n0Zeta * (LE1u - 1) := mul_le_mul_of_nonneg_left (by linarith) s0
  have hd0 : 0 ≤ dN n0Zeta (cbarU / t1U) := dN_nonneg hn hv0
  have hb : max 0 bBt1 ≤ SP2u * N1u * (LBt1u + 1) := by
    have hB0 : 0 ≤ SP2u * N1u * (LBt1u + 1) := by unfold SP2u N1u LBt1u; norm_num
    apply max_le hB0
    have h1 := log_bt1_le
    have h2 := cBU_nonneg
    have h3 := cBU_le
    unfold bBt1
    have s1 : cBU * (log (kapU * ((exp 1 + 1) * t1U + cbarU)) + 1) ≤ cBU * (LBt1u + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    have s2 : cBU * (LBt1u + 1) ≤ SP2u * N1u * (LBt1u + 1) :=
      mul_le_mul_of_nonneg_right h3 (by unfold LBt1u; norm_num)
    linarith
  have hv1 : 1 + cbarU / t1U ≤ 1 + CBu * 100000 := by rw [cbar_div_t1]; linarith [cbar_le]
  have hV : dN n0Zeta (cbarU / t1U) + (1 + cbarU / t1U) * max 0 bBt1 ≤
      SP2u * n0Zeta * (LE1u - 1) + (1 + CBu * 100000) * (SP2u * N1u * (LBt1u + 1)) := by
    have := mul_le_mul hv1 hb (le_max_left _ _) (by unfold CBu; norm_num)
    linarith
  have hV0 : 0 ≤ dN n0Zeta (cbarU / t1U) + (1 + cbarU / t1U) * max 0 bBt1 :=
    add_nonneg hd0 (mul_nonneg (by linarith) (le_max_left _ _))
  have hKV : kT1 * (dN n0Zeta (cbarU / t1U) + (1 + cbarU / t1U) * max 0 bBt1) ≤
      ST1u * (1 / RTl) * (SP2u * n0Zeta * (LE1u - 1) + (1 + CBu * 100000) * (SP2u * N1u * (LBt1u + 1))) :=
    mul_le_mul hk hV hV0 (by unfold ST1u RTl; norm_num)
  have hfin : SKLu * (ST1u * (1 / RTl) * (SP2u * n0Zeta * (LE1u - 1) +
      (1 + CBu * 100000) * (SP2u * N1u * (LBt1u + 1)))) ≤ A0I := by
    unfold SKLu ST1u RTl SP2u n0Zeta LE1u CBu N1u LBt1u A0I; norm_num
  rw [e]
  calc sqrt (kapU * lamU) * (kT1 * (dN n0Zeta (cbarU / t1U) + (1 + cbarU / t1U) * max 0 bBt1))
      ≤ SKLu * (ST1u * (1 / RTl) * (SP2u * n0Zeta * (LE1u - 1) +
          (1 + CBu * 100000) * (SP2u * N1u * (LBt1u + 1)))) :=
        mul_le_mul SKLu_ge hKV (mul_nonneg kT1_nonneg hV0) (by unfold SKLu; norm_num)
    _ ≤ A0I := hfin

/-- `(κλ)^{1/2} E_hi ≤ A0I`. -/
theorem EhighU_le : sqrt (kapU * lamU) * EhighU ≤ A0I := by
  have hc0 := cbarU_nonneg
  have hz : max 0 (bAzN - cstarU) = 0 := max_eq_left bAz_sub_cstar_neg.le
  have hb : max 0 betaT1 = 0 := max_eq_left betaT1_neg.le
  have e : EhighU = w4 cbarU * dN n0Zeta cbarU := by unfold EhighU; rw [hz, hb]; ring
  have hw : w4 cbarU ≤ 1 / RCl :=
    w4_le_of (by unfold CBl; norm_num) CBl_le (by unfold RCl; norm_num) (by unfold RCl CBl; norm_num)
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hlog := log_e1_cbar_le
  have he := exp_pos 1
  have hlog1 : 1 ≤ log (exp 1 + 1 + cbarU) := by
    have h := log_le_log he (by linarith : exp 1 ≤ exp 1 + 1 + cbarU)
    rwa [log_exp] at h
  have hd : dN n0Zeta cbarU ≤ SP2u * n0Zeta * (LECu - 1) := by
    rw [dN_eq n0Zeta hc0]
    have s1 : sqrt (π / 2) * n0Zeta ≤ SP2u * n0Zeta := mul_le_mul_of_nonneg_right SP2u_ge hn
    have s0 : 0 ≤ SP2u * n0Zeta := by unfold SP2u n0Zeta; norm_num
    calc sqrt (π / 2) * n0Zeta * (log (exp 1 + 1 + cbarU) - 1)
        ≤ SP2u * n0Zeta * (log (exp 1 + 1 + cbarU) - 1) := mul_le_mul_of_nonneg_right s1 (by linarith)
      _ ≤ SP2u * n0Zeta * (LECu - 1) := mul_le_mul_of_nonneg_left (by linarith) s0
  have hd0 : 0 ≤ dN n0Zeta cbarU := dN_nonneg hn hc0
  have hw0 := (w4_pos cbarU).le
  have h1 : w4 cbarU * dN n0Zeta cbarU ≤ 1 / RCl * (SP2u * n0Zeta * (LECu - 1)) :=
    mul_le_mul hw hd hd0 (by unfold RCl; norm_num)
  have h3 : SKLu * (1 / RCl * (SP2u * n0Zeta * (LECu - 1))) ≤ A0I := by
    unfold SKLu RCl SP2u n0Zeta LECu A0I; norm_num
  rw [e]
  calc sqrt (kapU * lamU) * (w4 cbarU * dN n0Zeta cbarU)
      ≤ SKLu * (1 / RCl * (SP2u * n0Zeta * (LECu - 1))) :=
        mul_le_mul SKLu_ge h1 (mul_nonneg hw0 hd0) (by unfold SKLu; norm_num)
    _ ≤ A0I := h3

/-! ### Box lemmas -/

/-- D1 branch on `[u₀,u₁] ⊆ [0,∞)` (as `box_le`, with `[b_A]⁺ ≤ BADu`, `n₀^{D1}`, target `A0I`). -/
theorem dbox_le {u0 u1 r a La : ℝ} (h0 : 0 ≤ u0) (hr : 0 < r) (hr4 : r ^ 4 ≤ 1 + u0 ^ 2)
    (ha : 0 < a) (hLa : log a ≤ La)
    (hfin : SKLu * ((BADu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +
      SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1)) / r) ≤ A0I) :
    ∀ u, u0 ≤ u → u ≤ u1 → gD u ≤ A0I := by
  intro u hu0 hu1
  have hu : 0 ≤ u := h0.trans hu0
  have hpi := pi_pos
  have he := e_gt_27
  have he0 := exp_pos 1
  have hx : 0 < exp 1 + 1 + u := by linarith
  have hlog : log (exp 1 + 1 + u) ≤ La + (Eu + 1 + u1) / a - 1 := by
    have hEu := Eu_ge
    have h1 : log (exp 1 + 1 + u) ≤ log (Eu + 1 + u1) := log_le_log hx (by linarith)
    have h2 := log_le_tangent (by linarith : 0 < Eu + 1 + u1) ha
    linarith
  have hlog1 : 1 ≤ log (exp 1 + 1 + u) := by
    have h := log_le_log he0 (by linarith : exp 1 ≤ exp 1 + 1 + u)
    rwa [log_exp] at h
  have hk0 : (0 : ℝ) < kapU := by unfold kapU; norm_num
  have hlm : log (kapU * (exp 1 + 1 + u)) = log kapU + log (exp 1 + 1 + u) :=
    log_mul hk0.ne' hx.ne'
  have hl0 : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by
    apply log_nonneg; unfold kapU; nlinarith
  have hlk := LKu_ge
  have hN1 := N1u_ge
  have hin : 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π ≤
      N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u := by
    have a1 : 1 / π * log (kapU * (exp 1 + 1 + u)) ≤ N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) :=
      mul_le_mul hN1 (by rw [hlm]; linarith) hl0 (by unfold N1u; norm_num)
    linarith
  have hin0 : 0 ≤ 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π := by positivity
  have hB : bBN u ≤ SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u) := by
    unfold bBN; exact mul_le_mul SP2u_ge hin hin0 (by unfold SP2u; norm_num)
  have hB0 := bBN_nonneg hu
  have hn : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num
  have hD : dN n0D1 u ≤ SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1) := by
    rw [dN_eq n0D1 hu]
    have e0 : 0 ≤ log (exp 1 + 1 + u) - 1 := by linarith
    have e1 : log (exp 1 + 1 + u) - 1 ≤ (La + (Eu + 1 + u1) / a - 1) - 1 := by linarith
    have s1 : sqrt (π / 2) * n0D1 ≤ SP2u * n0D1 := mul_le_mul_of_nonneg_right SP2u_ge hn
    have s0 : 0 ≤ SP2u * n0D1 := by unfold SP2u n0D1; norm_num
    calc sqrt (π / 2) * n0D1 * (log (exp 1 + 1 + u) - 1)
        ≤ SP2u * n0D1 * (log (exp 1 + 1 + u) - 1) := mul_le_mul_of_nonneg_right s1 e0
      _ ≤ SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1) := mul_le_mul_of_nonneg_left e1 s0
  have hD0 := dN_nonneg hn hu
  have hA := maxbAd_le
  have hA0 := le_max_left 0 bAdN
  have hnum : max 0 bAdN + (1 + u) * bBN u + dN n0D1 u ≤
      BADu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +
        SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1) := by
    have : (1 + u) * bBN u ≤ (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) :=
      mul_le_mul (by linarith) hB hB0 (by linarith)
    linarith
  have hnum0 : 0 ≤ max 0 bAdN + (1 + u) * bBN u + dN n0D1 u :=
    add_nonneg (add_nonneg hA0 (mul_nonneg (by linarith) hB0)) hD0
  have hw : w4 u ≤ 1 / r := w4_le_of h0 hu0 hr hr4
  have hw0 := (w4_pos u).le
  have hprod : w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u) ≤
      (BADu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +
        SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1)) / r := by
    rw [div_eq_mul_one_div, mul_comm _ (1 / r)]
    exact mul_le_mul hw hnum hnum0 (by positivity)
  have hsk := SKLu_ge
  have hP0 : 0 ≤ w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u) := mul_nonneg hw0 hnum0
  unfold gD
  calc sqrt (kapU * lamU) * (w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u))
      ≤ SKLu * ((BADu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +
        SP2u * n0D1 * ((La + (Eu + 1 + u1) / a - 1) - 1)) / r) :=
        mul_le_mul hsk hprod hP0 (by unfold SKLu; norm_num)
    _ ≤ A0I := hfin

/-- ζ′ branch on `[u₀,u₁] ⊆ [0,∞)`: `U_ζ(u) − (L_*/2) φ̃(u) ≤ 0`. -/
theorem zbox_le {u0 u1 a La : ℝ} (h0 : 0 ≤ u0) (ha : 0 < a) (hLa : log a ≤ La)
    (hF : La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2 ≤ 0)
    (hfin : BAZu - LSlo / 2 * (SPIl * n0D1 + S2Pl * N1l) +
      (1 + u0) * (SP2l * N1l) * (La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2) +
      SP2u * n0Zeta * (La + (Eu + 1 + u1) / a - 1 - 1) ≤ 0) :
    ∀ u, u0 ≤ u → u ≤ u1 → gZI u ≤ 0 := by
  intro u hu0 hu1
  have hu : 0 ≤ u := h0.trans hu0
  have he := e_gt_27
  have he0 := exp_pos 1
  have hx : 0 < exp 1 + 1 + u := by linarith
  have hlog : log (exp 1 + 1 + u) ≤ La + (Eu + 1 + u1) / a - 1 := by
    have hEu := Eu_ge
    have h1 : log (exp 1 + 1 + u) ≤ log (Eu + 1 + u1) := log_le_log hx (by linarith)
    have h2 := log_le_tangent (by linarith : 0 < Eu + 1 + u1) ha
    linarith
  have hlog1 : 1 ≤ log (exp 1 + 1 + u) := by
    have h := log_le_log he0 (by linarith : exp 1 ≤ exp 1 + 1 + u)
    rwa [log_exp] at h
  have hA := bAzN_le
  have hL := LSlo_le
  have hcA := cAU_ge
  have hcB := cBU_ge
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hCA0 : 0 ≤ SPIl * n0D1 + S2Pl * N1l := by unfold SPIl n0D1 S2Pl N1l; norm_num
  have hCB0 : 0 ≤ SP2l * N1l := by unfold SP2l N1l; norm_num
  have hLS0 : 0 ≤ LSlo / 2 := by unfold LSlo; norm_num
  have h1 : LSlo / 2 * (SPIl * n0D1 + S2Pl * N1l) ≤ LstarU / 2 * cAU :=
    mul_le_mul (by linarith) hcA hCA0 (by linarith)
  have hcB0 : 0 ≤ cBU := le_trans hCB0 hcB
  have hFle : log (exp 1 + 1 + u) + 1 - LstarU / 2 ≤ La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2 := by
    linarith
  have h2 : (1 + u) * cBU * (log (exp 1 + 1 + u) + 1 - LstarU / 2) ≤
      (1 + u0) * (SP2l * N1l) * (La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2) := by
    have s1 : (1 + u) * cBU * (log (exp 1 + 1 + u) + 1 - LstarU / 2) ≤
        (1 + u) * cBU * (La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2) :=
      mul_le_mul_of_nonneg_left hFle (mul_nonneg (by linarith) hcB0)
    have s2 : (1 + u0) * (SP2l * N1l) ≤ (1 + u) * cBU :=
      mul_le_mul (by linarith) hcB hCB0 (by linarith)
    have s3 : (1 + u) * cBU * (La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2) ≤
        (1 + u0) * (SP2l * N1l) * (La + (Eu + 1 + u1) / a - 1 + 1 - LSlo / 2) :=
      mul_le_mul_of_nonpos_right s2 hF
    linarith
  have hD : dN n0Zeta u ≤ SP2u * n0Zeta * (La + (Eu + 1 + u1) / a - 1 - 1) := by
    rw [dN_eq n0Zeta hu]
    have e0 : 0 ≤ log (exp 1 + 1 + u) - 1 := by linarith
    have e1 : log (exp 1 + 1 + u) - 1 ≤ La + (Eu + 1 + u1) / a - 1 - 1 := by linarith
    have s1 : sqrt (π / 2) * n0Zeta ≤ SP2u * n0Zeta := mul_le_mul_of_nonneg_right SP2u_ge hn
    have s0 : 0 ≤ SP2u * n0Zeta := by unfold SP2u n0Zeta; norm_num
    calc sqrt (π / 2) * n0Zeta * (log (exp 1 + 1 + u) - 1)
        ≤ SP2u * n0Zeta * (log (exp 1 + 1 + u) - 1) := mul_le_mul_of_nonneg_right s1 e0
      _ ≤ SP2u * n0Zeta * (La + (Eu + 1 + u1) / a - 1 - 1) := mul_le_mul_of_nonneg_left e1 s0
  have e : gZI u = (bAzN - LstarU / 2 * cAU) + (1 + u) * cBU * (log (exp 1 + 1 + u) + 1 - LstarU / 2) +
      dN n0Zeta u := by
    unfold gZI UzN phitU cBU; ring
  rw [e]
  linarith
"""


TEMPLATE_B = r"""/-! ### (i+): `a₀' ≤ A0I` -/

/-- Segment entry: `(κλ)^{1/2} [φ₀'(u)]⁺ ≤ A0I` for `0 ≤ u ≤ c̄`. -/
theorem a0I_segment_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ cbarU) :
    sqrt (kapU * lamU) * max 0 (phi0I u) ≤ A0I := by
  have hc := cbar_le
  have hz : gZI u ≤ 0 := gZI_le h0 (h1.trans hc)
  have hB0 := bBN_nonneg h0
  have hD0 := dN_nonneg (show (0 : ℝ) ≤ n0D1 by unfold n0D1; norm_num) h0
  have hyp0 : 0 ≤ max 0 bAdN + (1 + u) * bBN u + dN n0D1 u :=
    add_nonneg (add_nonneg (le_max_left _ _) (mul_nonneg (by linarith) hB0)) hD0
  have hy : yN u ≤ max 0 bAdN + (1 + u) * bBN u + dN n0D1 u := by
    unfold yN; linarith [le_max_right 0 bAdN]
  have hm : max (UzN u - LstarU / 2 * phitU u) (yN u) ≤ max 0 bAdN + (1 + u) * bBN u + dN n0D1 u := by
    unfold gZI at hz
    exact max_le (hz.trans hyp0) hy
  have hw0 := (w4_pos u).le
  have hP : max 0 (phi0I u) ≤ w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u) := by
    unfold phi0I
    exact max_le (mul_nonneg hw0 hyp0) (mul_le_mul_of_nonneg_left hm hw0)
  have hs : 0 ≤ sqrt (kapU * lamU) := Real.sqrt_nonneg _
  have hg := gD_le h0 (h1.trans hc)
  unfold gD at hg
  calc sqrt (kapU * lamU) * max 0 (phi0I u)
      ≤ sqrt (kapU * lamU) * (w4 u * (max 0 bAdN + (1 + u) * bBN u + dN n0D1 u)) :=
        mul_le_mul_of_nonneg_left hP hs
    _ ≤ A0I := hg

/-- `(κλ)^{1/2} c_d ≤ A0I` (`c_d` is the D1 branch at `u = c̄`). -/
theorem cdU_le : sqrt (kapU * lamU) * cdU ≤ A0I := by
  have hc0 := cbarU_nonneg
  have hB0 := bBN_nonneg hc0
  have e : cdU = w4 cbarU * (max 0 bAdN + (1 + cbarU) * bBN cbarU + dN n0D1 cbarU) := by
    unfold cdU; rw [max_eq_right hB0]; ring
  have hg := gD_le hc0 cbar_le
  unfold gD at hg
  rw [e]; exact hg

theorem cdU_nonneg : 0 ≤ cdU := by
  have hc0 := cbarU_nonneg
  have hB0 := bBN_nonneg hc0
  have hD0 := dN_nonneg (show (0 : ℝ) ≤ n0D1 by unfold n0D1; norm_num) hc0
  unfold cdU
  exact mul_nonneg (w4_pos _).le (add_nonneg (mul_nonneg (by linarith) (le_max_left _ _))
    (add_nonneg (le_max_left _ _) hD0))

/-- Curve entry: `(κλ)^{1/2} max(E_lo, E_hi, c_d) ≤ A0I`. -/
theorem a0I_curve_le : sqrt (kapU * lamU) * curveI ≤ A0I := by
  have hs : 0 ≤ sqrt (kapU * lamU) := Real.sqrt_nonneg _
  unfold curveI
  rw [mul_max_of_nonneg _ _ hs, mul_max_of_nonneg _ _ hs]
  exact max_le (max_le ElowU_le EhighU_le) cdU_le

theorem A0I_le_A0 : A0I ≤ 186 / 25 := by unfold A0I; norm_num
"""


def compose_block(S, A0I, doc='iplus1'):
    def P(x):
        return lq(x)
    t = []
    w = t.append
    w("/-! ## (i+) (definitions.md Sürüm 1.5/1.5a): `a₀ ≤ A0I` and the Lean-certified C bound")
    w("")
    w("Hand-edited section (not produced by `gen_sharp.py`); its numbers are produced by")
    w("`code/numerics/cert_box_iplus.py` (results/faz5_iplus). `a0Val` above is now the (i+) value `a₀'`. -/")
    w("")
    w("/-- `𝔰^♯` with `a₀ ≤ A0I` (the other inputs as in `Inputs.Bounds`). -/")
    w(f"theorem enc_s_I (I : Inputs) (hI : I.Bounds) (ha0 : Enc I.a0 0 {P(A0I)}) : Enc (s I) {P(S['s'][0])} {P(S['s'][1])} := by")
    w(f"  have h1 : Enc (I.a0 / L) (0 : ℝ) {P(S['h1'][1])} := Enc.div_nn ha0 enc_L (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w(f"  have h2 : Enc (I.a1 + (I.a0 / L)) (0 : ℝ) {P(S['h2'][1])} := Enc.add hI.a1 h1 (by norm_num) (by norm_num)")
    w(f"  have h3 : Enc (N34 * L) {P(S['h3'][0])} {P(S['h3'][1])} := Enc.mul_nn enc_N34 enc_L (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w(f"  have h4 : Enc ((sigS I) / (N34 * L)) {P(S['h4'][0])} {P(S['h4'][1])} := Enc.div_nn (enc_sigS I hI) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w(f"  have h5 : Enc ((I.a1 + (I.a0 / L)) + ((sigS I) / (N34 * L))) {P(S['s'][0])} {P(S['s'][1])} := Enc.add h2 h4 (by norm_num) (by norm_num)")
    w("  exact h5")
    w("")
    w("/-- `K⁺_*` with `a₀ ≤ A0I`. -/")
    w(f"theorem enc_Kp_I (I : Inputs) (hI : I.Bounds) (ha0 : Enc I.a0 0 {P(A0I)}) : Enc (Kp I) {P(S['K5'][0])} {P(S['K5'][1])} := by")
    w(f"  have h1 : Enc (Real.sqrt (i I)) {P(S['sqi'][0])} {P(S['sqi'][1])} := Enc.sqrt (enc_i I hI) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w(f"  have h2 : Enc ((s I) * (Real.sqrt (i I))) {P(S['K2'][0])} {P(S['K2'][1])} := Enc.mul_nn (enc_s_I I hI ha0) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w(f"  have h3 : Enc (((s I) * (Real.sqrt (i I))) + (j I)) {P(S['K3'][0])} {P(S['K3'][1])} := Enc.add h2 (enc_j I hI) (by norm_num) (by norm_num)")
    w(f"  have h4 : Enc ((((s I) * (Real.sqrt (i I))) + (j I)) + b) {P(S['K4'][0])} {P(S['K4'][1])} := Enc.add h3 enc_b (by norm_num) (by norm_num)")
    w(f"  have h5 : Enc (((((s I) * (Real.sqrt (i I))) + (j I)) + b) ^ 2) {P(S['K5'][0])} {P(S['K5'][1])} := Enc.pow_nn h4 (by norm_num) 2 (by norm_num) (by norm_num)")
    w("  exact h5")
    w("")
    w(f"/-- The rational composition with `a₀ ≤ A0I`: `≤ R_new = {lqb(S['R_new'])}`. -/")
    w("theorem C_formula_bounds_le_I :")
    w("    C_formula (196646464807 / 100000000000) (250000000000000000 / 108933754908314183 : ℝ) (72616701003281697 / 7114802404439558140000 : ℝ) (1000000000000 / 94247443667)")
    w(f"      {P(S['K5'][1])} (161675000000000000 / 785832864896626947 : ℝ) ≤ {P(S['R_new'])} := by")
    w("  unfold C_formula")
    w("  norm_num")
    w("")
    w("/-- `a₀' ≤ A0I` (`Box.a0I_segment_le`, `Box.a0I_curve_le`). -/")
    w(f"theorem enc_a0Val_I' : Enc a0Val 0 {P(A0I)} := by")
    w("  have h := enc_a0Val_I")
    w("  unfold Box.A0I at h")
    w("  exact h")
    w("")
    w(f"/-- **(i+) Lean-certified C.** The boxed formula with `a₀ = a₀'` (`a0Val`) is `≤ {lqb(S['R_new'])}`. No")
    if doc == 'iplus2':
        w("hypothesis. `C_le_C_A` (`≤ C_A = 311/100`, definitions.md Sürüm 1.5) is proved from this bound. -/")
    else:
        w("hypothesis. `C_le_C_A` (`≤ 22/5`) is unchanged. -/")
    w("theorem C_le_C_I : C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))")
    w(f"    (Kp (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11))) Nterm ≤ {P(S['R_new'])} := by")
    w("  have hc := enc_cL11")
    w("  have hc0 : 0 ≤ cL11 := le_trans (by norm_num) hc.1")
    w("  have hI : (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11)).Bounds :=")
    w("    inputsOf_bounds (by unfold Box.n0D1; exact ⟨by norm_num, by norm_num⟩)")
    w("      (by unfold Box.n0Zeta; exact ⟨by norm_num, by norm_num⟩) enc_a0Val")
    w("      ⟨z0_nonneg, Box.z0_le.trans (by norm_num)⟩ ⟨J10_nonneg hc0, (Box.J10_le hc0).trans (by linarith [hc.2])⟩")
    w("  have hK := enc_Kp_I _ hI enc_a0Val_I'")
    w("  have hF2 := enc_F2")
    w("  have heta := enc_eta")
    w("  have hN := enc_Nterm")
    w("  have hF1pos : 0 ≤ F1 (207 / 50) := by")
    w("    have hb : (0 : ℝ) ≤ 207 / 50 := by norm_num")
    w("    have hrw := rpow_neg_half hb")
    w("    have hs1 : (1 : ℝ) ≤ Real.sqrt (207 / 50) := by")
    w("      rw [Real.le_sqrt (by norm_num) hb]; norm_num")
    w("    have hle : 1 / Real.sqrt (207 / 50) ≤ 1 := by")
    w("      rw [div_le_one (lt_of_lt_of_le one_pos hs1)]; exact hs1")
    w("    unfold F1")
    w("    rw [hrw]")
    w("    exact div_nonneg zero_le_one (by linarith)")
    w("  have hmb : (0 : ℝ) < m_b (207 / 50) (667 / 1250) := lt_of_lt_of_le (by norm_num) m_b_ge")
    w("  have hF3pos : 0 ≤ 1 / m_b (207 / 50) (667 / 1250) := (one_div_pos.2 hmb).le")
    w("  have h := C_formula_le hF1pos F1_le (hF2.nonneg (by norm_num)) hF2.2 (heta.nonneg (by norm_num)) heta.2")
    w("    (by norm_num) hF3pos F3_le (hK.nonneg (by norm_num)) hK.2 hN.2")
    w("  exact h.trans C_formula_bounds_le_I")
    return "\n".join(t)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--base', required=True, help='frozen BoxLemmaU.lean (v8.1)')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--compose-doc', choices=['iplus1', 'iplus2'], default='iplus1',
                    help='iplus1 (default): Asama 1 text, byte-identical; iplus2 (faz5_iplus2, C_A = 311/100): only the '
                         'second doc-string line of C_le_C_I differs')
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    logf = open(os.path.join(args.out, 'cert_log.txt'), 'w', encoding='utf-8', newline='\n')

    def log(*a):
        s = ' '.join(str(x) for x in a)
        print(s)
        logf.write(s + '\n')
        logf.flush()

    man = {}
    for line in open(FREEZE_MANIFEST, encoding='utf-8'):
        h, p = line.strip().split(' *', 1)
        man[p] = h
    base_sha = sha256(args.base)
    assert base_sha == man[BOX_REL], 'base BoxLemmaU.lean is not the frozen v8.1 file'
    sharp_path = os.path.join(ROOT, SHARPB_REL)
    assert sha256(sharp_path) == man[SHARPB_REL]
    base = open(args.base, encoding='utf-8', newline='').read()
    C = parse_consts(base)
    D = parse_sharp(open(sharp_path, encoding='utf-8').read())
    log('seed', args.seed, 'base sha', base_sha)
    K = new_constants(C)
    log('constants', {k: str(v) for k, v in K.items()})

    attempts = [(5, F(1, 10 ** 5)), (4, F(1, 10 ** 4)), (3, F(1, 10 ** 3))]
    chosen = None
    for d, tol in attempts:
        A0I = ceil_r(A0_RIG + tol, d)
        ok, R = scalar_checks(C, K, A0I)
        log('try A0I', A0I, float(A0I), 'scalar ok', ok, {k: float(v) for k, v in R.items()})
        if not ok:
            continue
        dbx = d_boxes(C, K, A0I, log, 600)
        if dbx is None:
            log('  D1 boxes failed or > 600')
            continue
        log('  D1 boxes', len(dbx))
        chosen = (d, tol, A0I, R, dbx)
        break
    assert chosen is not None, 'no A0I'
    d, tol, A0I, R, dbx = chosen
    zbx = z_boxes(C, K, log)
    log('zeta boxes', len(zbx))
    # Compose numbers
    S = compose_numbers(D, A0I)
    S['sqi'] = D['sqrt_i']
    Sold = regression_old(D)
    old_R = F(4353201093663, 1000000000000)
    reg_ok = Sold['C_exact_upper'] <= old_R and S['h3'] == D['N34L']
    log('regression (a0<=186/25): C_exact_upper', float(Sold['C_exact_upper']), '<= 4.353201093663 :', reg_ok)
    # Enc side-condition checks (exact)
    Llo, Lhi = D['enc_L']
    assert S['h1'][1] >= A0I / Llo
    sl, su = S['s']
    sq = S['sqi']
    assert sl >= 0 and sq[0] >= 0
    assert S['K2'][1] >= su * sq[1] and S['K2'][0] <= sl * sq[0]
    assert S['K5'][1] >= S['K4'][1] ** 2 and S['K5'][0] <= S['K4'][0] ** 2
    log('s', [float(x) for x in S['s']], 'Kp', [float(x) for x in S['K5']], 'C_exact', float(S['C_exact_upper']),
        'R_new', S['R_new'], float(S['R_new']))

    max_d = max(b['bound'] for b in dbx)
    metrics = {
        'A0I': str(A0I), 'A0I_decimal': float(A0I), 'A0I_digits': d, 'A0I_tol': str(tol),
        'a0_rig_input': str(A0_RIG),
        'D1_boxes': len(dbx), 'zeta_boxes': len(zbx), 'D1_box_bound_max': str(max_d),
        'D1_box_bound_max_decimal': float(max_d),
        'scalar_checks': {k: str(v) for k, v in R.items()},
        'scalar_checks_decimal': {k: float(v) for k, v in R.items()},
        'constants': {k: str(v) for k, v in K.items()},
        's_enclosure': [str(x) for x in S['s']], 'Kp_enclosure': [str(x) for x in S['K5']],
        'C_exact_upper': str(S['C_exact_upper']), 'C_exact_upper_decimal': float(S['C_exact_upper']),
        'R_new': str(S['R_new']), 'R_new_decimal': float(S['R_new']),
        'regression_old_C_exact_upper': str(Sold['C_exact_upper']),
        'regression_old_C_exact_upper_decimal': float(Sold['C_exact_upper']),
        'regression_ok': reg_ok,
        'L38_A0I_lt_3_2692': A0I < F(32692, 10000),
        'margins_threshold_minus_R_new': {t: float(F(t) - S['R_new']) for t in ['3.11', '3.12', '3.15']},
        'base_sha256': base_sha,
        'D1_box_list': [{k: (str(v) if isinstance(v, F) else v) for k, v in b.items()} for b in dbx],
        'zeta_box_list': [{k: (str(v) if isinstance(v, F) else v) for k, v in b.items()} for b in zbx],
    }
    block, anchors = lean_box_block(C, K, A0I, dbx, zbx)
    metrics['anchors'] = len(anchors)
    cblock = compose_block(S, A0I, args.compose_doc)
    metrics['compose_doc'] = args.compose_doc
    with open(os.path.join(args.out, 'compose_iplus_block.lean.txt'), 'w', encoding='utf-8', newline='\n') as f:
        f.write(cblock + '\n')
    lines = base.split('\n')
    assert lines[0] == 'import Goldbach.Cert.BoxN0'
    idx = max(i for i, l in enumerate(lines) if l == 'end Goldbach.Cert.Box')
    new = [lines[0], 'import Goldbach.Cert.Enc'] + lines[1:idx] + block.split('\n') + [''] + lines[idx:]
    txt = '\n'.join(new)
    outp = os.path.join(ROOT, BOX_REL)
    metrics['generated_BoxLemmaU_sha256'] = hashlib.sha256(txt.encode('utf-8')).hexdigest()
    metrics['current_BoxLemmaU_sha256'] = sha256(outp)
    metrics['current_equals_generated'] = metrics['generated_BoxLemmaU_sha256'] == metrics['current_BoxLemmaU_sha256']
    log('generated BoxLemmaU sha', metrics['generated_BoxLemmaU_sha256'], 'current', metrics['current_BoxLemmaU_sha256'],
        'equal', metrics['current_equals_generated'])
    if args.write:
        with open(outp, 'w', encoding='utf-8', newline='') as f:
            f.write(txt)
        metrics['written_BoxLemmaU_sha256'] = sha256(outp)
        log('wrote', outp, metrics['written_BoxLemmaU_sha256'])
    metrics['compose_block_sha256'] = hashlib.sha256((cblock + '\n').encode('utf-8')).hexdigest()
    with open(os.path.join(args.out, 'cert_metrics.json'), 'w', encoding='utf-8', newline='\n') as f:
        json.dump(metrics, f, indent=1, ensure_ascii=False)
    log('done')


if __name__ == '__main__':
    main()
