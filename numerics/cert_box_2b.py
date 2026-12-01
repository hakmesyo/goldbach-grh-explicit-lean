"""Faz 5 adim 2b: kutu/aralik sertifikalari ureticisi (N07, N08, N10, N22, N23, N26) ve C butce olcumu.

On kayit: results/faz5_step2b/<damga>/prereg.md (hesaptan once yazilir).

Ne yapar (deterministik; --seed yalniz kayit icindir):
  1. N07/N08: BoxN0.lean'deki rasyonel sabitleri (teget noktasi k, log sinirlari, Taylor parametreleri)
     Lean'in norm_num ile kontrol edecegi AYNI rasyonel esitsizliklerle (fractions.Fraction, kesin) yeniden dogrular.
  2. N26 (Lemma U a0): [0, cbar_u] uzerinde kutu listesi uretir; her kutu icin Lean'deki genel lemma
     `box_le`nin rasyonel kosullarini (r^4 <= 1+u0^2, teget-log capasi, son esitsizlik) kesin kesirle dogrular
     ve Goldbach/Cert/BoxLemmaU.lean dosyasini yazar.
  3. N10 ((E*)(ii), Lemma A7): 46 monomun (a, b_j, c_j) verisini C_4d.build_Q ile kurar, c_j icin asagi
     yuvarlanmis rasyonel alt sinirlar ve L_* icin alt sinir secer, A7 kosulunu kesin kesirle dogrular ve
     Goldbach/Cert/BoxEstar.lean dosyasini yazar.
  4. N22/N23: Quadrature.lean'deki kapali bicim ust sinirlarin (z0 <= Z0U, J1(0) <= JA + JB c_L11) degerini
     kesin kesirle dogrular.
  5. C butcesi: 'tumu kaba' senaryosunun Euler/c_Lambda kesimleri (P = M = 10^4) ile, bu adimin sertifikali
     degerleri (n0D1, n0z, a0, z0, J10) yerine konarak C'nin titiz ust siniri (arb) hesaplanir.

Calistirma (proje kokunden):
    <data>/venv/Scripts/python.exe -B code/numerics/cert_box_2b.py \
        --out results/faz5_step2b/<damga> --lean-dir code/lean/Goldbach/Cert --seed 0
"""
import argparse
import json
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as F
from math import factorial, isqrt

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean_certs"))
import params  # noqa: E402

mp.mp.dps = 60

# ------------------------------------------------------------------ rasyonel kapsamalar (BoxCore.lean ile ayni)
PI_LO = F(314159265358979323846, 10 ** 20)
PI_HI = F(314159265358979323847, 10 ** 20)
E_LO = F(363916618873, 133877442384) - F(1, 10 ** 20)
E_HI = F(363916618873, 133877442384) + F(1, 10 ** 20)
KAP = F(937, 2000)  # main(): params.P()["kap"] (--params; Surum 1.1: 937/2000, Surum 1.3: 3773/10000)
LAM = F(667, 1250)
NSTAR = 64670000000000
N0D1 = F(372453, 500000)
N0Z = F(3091053, 500000)


def expLo(x, n, m):
    y = x / n
    return sum(y ** i / factorial(i) for i in range(m)) ** n


def expHi(x, n, m):
    y = x / n
    return (sum(y ** i / factorial(i) for i in range(m)) + y ** m * (m + 1) / (factorial(m) * m)) ** n


def mpf(x):
    return mp.mpf(x.numerator) / x.denominator


def ceil_r(x, d):
    """kesirli ust yuvarlama (d ondalik)"""
    v = x * 10 ** d
    q = -((-v.numerator) // v.denominator)
    return F(q, 10 ** d)


def floor_r(x, d):
    v = x * 10 ** d
    return F(v.numerator // v.denominator, 10 ** d)


def logU(a, d=12):
    """U >= log a (a >= 1) ve (n, m): a <= expLo(U, n, m)  [Lean: log_le_of_le_expLo]."""
    v = mp.log(mpf(a))
    U = F(int(mp.ceil(v * 10 ** d)), 10 ** d) + F(1, 10 ** d)
    n = max(1, int(mp.ceil(U)))
    for m in range(4, 40):
        if a <= expLo(U, n, m):
            return U, n, m
    raise RuntimeError("logU")


def logL(a, d=12):
    """L <= log a (a >= 1) ve (n, m): expHi(L, n, m) <= a, L/n <= 1  [Lean: le_log_of_expHi_le]."""
    v = mp.log(mpf(a))
    L = F(int(mp.floor(v * 10 ** d)), 10 ** d) - F(1, 10 ** d)
    n = max(1, int(mp.ceil(L)))
    for m in range(4, 40):
        if expHi(L, n, m) <= a:
            return L, n, m
    raise RuntimeError("logL")


def lean_q(x):
    """Fraction -> Lean reel literal"""
    x = F(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def lean_qb(x):
    x = F(x)
    if x.denominator == 1:
        return f"{x.numerator}"
    return f"{x.numerator} / {x.denominator}"


# ------------------------------------------------------------------ 1. N07 / N08 (BoxN0.lean sabitleri)
def check_n0():
    out = {}
    I_HI, I_LO = 1 / PI_LO, 1 / PI_HI
    G = F(22737, 100000)
    # log(5/(14 pi)) <= -V5, log(19/(14 pi)) <= -V19   (BoxN0: log_c5_le, log_c19_le)
    V5, V19 = F(2174349303029, 10 ** 12), F(839348236297, 10 ** 12)
    assert expHi(V5, 3, 13) <= 14 * PI_LO / 5 and V5 / 3 <= 1
    assert expHi(V19, 1, 13) <= 14 * PI_LO / 19 and V19 <= 1
    k = F(1378497, 200000)
    Uk = F(482607921909, 250000000000)
    assert k <= expLo(Uk, 2, 15)
    coef = [F(5, 7) * I + G + 2 / k for I in (I_HI, I_LO)]
    const = [F(5, 7) * I * (-V5 - 1) + F(1, 4) + G * (-V19) + 2 * (1 - V19) / k + 2 * Uk - 2 - F(1, 2)
             for I in (I_HI, I_LO)]
    assert max(coef) <= N0D1 and max(const) <= N0D1
    # t >= 5/7 dali (kaba): 1/4 + G(-1.79) + 2((1 - 1.79)/4 + log4 - 1) - 1/2 <= 0, G + 1/2 <= n0D1
    L6, L4 = F(179, 100), F(13862943616, 10 ** 10)
    assert expHi(L6, 2, 10) <= 6
    const2 = F(1, 4) + G * (-L6) + 2 * ((1 - L6) / 4 + L4 - 1) - F(1, 2)
    assert const2 <= 0 and G + F(1, 2) <= N0D1
    # tam supremum (yalniz rapor; mpmath)
    k1 = 5 / (7 * mp.pi)
    c5 = mp.log(mp.mpf(5) / (14 * mp.pi * mp.e))
    c19 = mp.log(mp.mpf(19) / (14 * mp.pi))

    def P(y):
        ell = y + c19
        return k1 * (y + c5) + mp.mpf(1) / 4 + mp.mpf("0.22737") * ell + 2 * mp.log(1 + ell) - mp.mpf("0.5")

    phi = lambda y: P(y) / (y + 1)  # noqa: E731
    ys = mp.findroot(lambda y: mp.diff(phi, y), 6.7)
    out["N07"] = {
        "n0D1": str(N0D1), "route": "tangent-line (no boxes): t<5/7 plateau + crude bound for t>=5/7",
        "tangent_k": str(k), "log_k_upper": str(Uk), "log_5_over_14pi_upper": str(-V5),
        "log_19_over_14pi_upper": str(-V19),
        "margin_coef": float(N0D1 - max(coef)), "margin_const": float(N0D1 - max(const)),
        "t_ge_5_7_branch_const": float(const2),
        "exact_sup_plateau_mpmath": mp.nstr(phi(ys), 20), "argmax_log_q": mp.nstr(ys, 12),
        "margin_to_exact_sup": float(mpf(N0D1) - phi(ys)),
    }
    # N08: e_lo * (1/pi_hi) * V2pi >= 7.77234 - n0z
    V2 = F(229734633301, 125000000000)
    assert expHi(V2, 2, 13) <= 2 * PI_LO
    need = F(777234, 100000) - N0Z
    have = E_LO * I_LO * V2
    assert have >= need
    two_B_e = 2 * (mp.e / (2 * mp.pi) * mp.log(1 / (2 * mp.pi)) + mp.mpf("0.112") + mp.mpf("3.77417"))
    # t >= e dal (kaba): -(1.79+1)(t/pi) + 0.47534 t/e + 7.297 <= n0z, t >= e
    tcoef = -(F(179, 100) + 1) * I_LO + F(47534, 100000) * F(10, 27)
    tconst = F(754834, 100000) - F(25134, 100000)
    assert tcoef < 0 and tcoef * F(27, 10) + tconst <= N0Z
    out["N08"] = {
        "n0zeta": str(N0Z), "route": "closed form: plateau 2N+(e) exact; t>=e crude",
        "log_2pi_lower": str(V2), "plateau_lower_bound_used": float(have), "needed": float(need),
        "margin": float(have - need), "two_N_zeta_e_mpmath": mp.nstr(two_B_e, 20),
        "margin_to_exact": float(mpf(N0Z) - two_B_e),
        "t_ge_e_branch_value_at_e": float(tcoef * F(27, 10) + tconst),
    }
    return out


# ------------------------------------------------------------------ 2. N26: Lemma U a0 kutulari
def a0_constants():
    C = {}
    d = 16
    C["N1u"] = ceil_r(1 / PI_LO, d)
    C["Eu"] = ceil_r(E_HI, d)
    C["EIu"] = ceil_r(1 / E_LO, d)

    def sqrt_up(x):  # s >= sqrt(x), s^2 >= x
        s = ceil_r(F(int(mp.floor(mp.sqrt(mpf(x)) * 10 ** d)), 10 ** d), d) + F(1, 10 ** d)
        assert s * s >= x
        return s

    C["SPIu"] = sqrt_up(PI_HI)
    C["S2Pu"] = sqrt_up(2 / PI_LO)
    C["SP2u"] = sqrt_up(PI_HI / 2)
    C["SKLu"] = sqrt_up(KAP * LAM)
    xlep = C["Eu"] + 2 * C["N1u"]
    C["LEPu"], C["LEP_n"], C["LEP_m"] = logU(xlep, 14)
    C["BAZu"] = ceil_r(C["SPIu"] * N0Z + C["S2Pu"] * (C["N1u"] * C["LEPu"] + C["N1u"] + N0Z * C["EIu"]), 14)
    s0 = isqrt(NSTAR)
    assert s0 * s0 <= NSTAR
    C["s0"] = F(s0)
    km = KAP - F(1, s0)
    assert km > 0
    C["cbar_u"] = ceil_r(2 * PI_HI * LAM / (km * km), 12)
    # kappa (e+1) > 1  =>  bBz(u) >= 0 for u >= 0
    assert KAP * (E_LO + 1) > 1
    return C


def num_bound(C, u1, a, La):
    """Lean box_le kosulundaki ust sinir: SKLu * (BAZu + (1+u1) * SP2u * (N1u*ell + N1u + n0z*EIu)) (r'ye bolunmeden)"""
    x = KAP * (C["Eu"] + 1 + u1)
    ell = La + x / a - 1
    Iu = C["N1u"] * ell + C["N1u"] + N0Z * C["EIu"]
    return C["SKLu"] * (C["BAZu"] + (1 + u1) * C["SP2u"] * Iu), ell


def r_lo(u0, d=15):
    """r <= (1+u0^2)^{1/4}, r^4 <= 1 + u0^2"""
    v = mp.root(1 + mpf(u0) ** 2, 4)
    r = F(int(mp.floor(v * 10 ** d)), 10 ** d)
    while r ** 4 > 1 + u0 ** 2:
        r -= F(1, 10 ** d)
    return r


def a0_boxes(C, A0, log):
    anchors = []  # (a, La, n, m)

    def anchor_for(x):
        # mevcut capalardan kosulu saglayan ilk; yoksa yeni capa x'e yakin
        return None

    boxes = []
    u0 = F(0)
    cb = C["cbar_u"]
    while u0 < cb:
        r = r_lo(u0)
        # en buyuk u1 (ikili arama, 10 ondalikli rasyonel); capa: once mevcutlar, sonra yeni
        def ok(u1, anc):
            a, La = anc[0], anc[1]
            nb, ell = num_bound(C, u1, a, La)
            return ell >= 0 and nb / r <= A0

        def new_anchor(u1):
            x = KAP * (C["Eu"] + 1 + u1)
            a = floor_r(x, 6)
            if a <= 1:
                a = x
            La, n, m = logU(a, 13)
            return (a, La, n, m)

        def best_u1(anc):
            if ok(cb, anc):
                return cb
            lo, hi = u0, cb
            if not ok(lo + F(1, 10 ** 9), anc):
                return None
            for _ in range(60):
                mid = floor_r((lo + hi) / 2, 10)
                if mid <= lo:
                    break
                if ok(mid, anc):
                    lo = mid
                else:
                    hi = mid
            return lo

        cand = []
        for anc in anchors:
            u1 = best_u1(anc)
            if u1 is not None and u1 > u0:
                cand.append((u1, anc))
        # yeni capa: kutu sonunun tahmini (mevcut en iyi ya da u0+1) etrafinda
        guess = max([c[0] for c in cand], default=min(cb, u0 + 1))
        for _ in range(3):
            anc = new_anchor(guess)
            u1 = best_u1(anc)
            if u1 is None or u1 <= u0:
                anc = new_anchor(u0)
                u1 = best_u1(anc)
            if u1 is None or u1 <= u0:
                break
            cand.append((u1, anc, "new"))
            guess = u1
        if not cand:
            raise RuntimeError(f"a0 kutusu bulunamadi u0={float(u0)} (A0 cok siki)")
        best = max(cand, key=lambda c: c[0])
        u1, anc = best[0], best[1]
        if len(best) == 3 and anc not in anchors:
            anchors.append(anc)
        elif anc not in anchors:
            anchors.append(anc)
        boxes.append({"u0": u0, "u1": u1, "r": r, "anchor": anchors.index(anc)})
        u0 = u1
        if len(boxes) > 5000:
            raise RuntimeError("cok fazla kutu")
    # son kontrol (kesin)
    for b in boxes:
        a, La, n, m = anchors[b["anchor"]]
        assert b["r"] > 0 and b["r"] ** 4 <= 1 + b["u0"] ** 2
        assert a <= expLo(La, n, m)
        nb, ell = num_bound(C, b["u1"], a, La)
        assert ell >= 0 and nb / b["r"] <= A0
    return boxes, anchors


def write_param_defs(w):
    w(f"noncomputable def kapU : ℝ := {lean_qb(KAP)}")
    w("noncomputable def lamU : ℝ := 667 / 1250")
    w("noncomputable def NstarU : ℝ := 64670000000000")
    w("/-- `κ_- = κ − N_*^{−1/2}`. -/")
    w("noncomputable def kapmU : ℝ := kapU - 1 / sqrt NstarU")
    w("/-- `c̄ = 2πλ/κ_-²`. -/")
    w("noncomputable def cbarU : ℝ := 2 * π * lamU / kapmU ^ 2")
    w("/-- `(1+u²)^{−1/4}` (written with square roots; `w4_eq_rpow`). -/")
    w("noncomputable def w4 (u : ℝ) : ℝ := 1 / sqrt (sqrt (1 + u ^ 2))")


def write_cbar_le(w, C):
    w("/-- `c̄ ≤ c̄_u`. -/")
    w("theorem cbar_le : cbarU ≤ CBu := by")
    w(f"  have hs : ({C['s0'].numerator} : ℝ) ≤ sqrt NstarU := by")
    w("    apply Real.le_sqrt_of_sq_le; unfold NstarU; norm_num")
    w(f"  have hkm : kapU - 1 / ({C['s0'].numerator} : ℝ) ≤ kapmU := by")
    w("    unfold kapmU")
    w("    have : 1 / sqrt NstarU ≤ 1 / (" + str(C['s0'].numerator) + " : ℝ) :=")
    w("      one_div_le_one_div_of_le (by norm_num) hs")
    w("    linarith")
    w(f"  have hk0 : (0 : ℝ) < kapU - 1 / ({C['s0'].numerator} : ℝ) := by unfold kapU; norm_num")
    w(f"  have hsq : (kapU - 1 / ({C['s0'].numerator} : ℝ)) ^ 2 ≤ kapmU ^ 2 :=")
    w("    pow_le_pow_left₀ hk0.le hkm 2")
    w("  have hpi := pi_hi")
    w("  have hpi0 := pi_pos")
    w("  unfold cbarU")
    w(f"  calc 2 * π * lamU / kapmU ^ 2 ≤ 2 * π * lamU / (kapU - 1 / ({C['s0'].numerator} : ℝ)) ^ 2 := by")
    w("        apply div_le_div_of_nonneg_left (by unfold lamU; positivity) (by positivity) hsq")
    w(f"    _ ≤ 2 * (314159265358979323847 / 100000000000000000000) * lamU /")
    w(f"          (kapU - 1 / ({C['s0'].numerator} : ℝ)) ^ 2 := by")
    w("        apply div_le_div_of_nonneg_right _ (by positivity)")
    w("        unfold lamU; nlinarith")
    w("    _ ≤ CBu := by unfold lamU kapU CBu; norm_num")
    w("")


def write_cover_ok(w):
    w("/-! ## Covering lemma -/")
    w("")
    w("/-- `CoverOK f M a [b₁,…,bₙ]`: `f ≤ M` on each `[a,b₁]`, `[b₁,b₂]`, … . -/")
    w("def CoverOK (f : ℝ → ℝ) (M : ℝ) : ℝ → List ℝ → Prop")
    w("  | _, [] => True")
    w("  | a, b :: l => (∀ u, a ≤ u → u ≤ b → f u ≤ M) ∧ CoverOK f M b l")
    w("")
    w("theorem CoverOK.spec {f : ℝ → ℝ} {M : ℝ} :")
    w("    ∀ (l : List ℝ) (a b : ℝ), CoverOK f M a (b :: l) → ∀ u, a ≤ u →")
    w("      u ≤ (b :: l).getLast (List.cons_ne_nil _ _) → f u ≤ M")
    w("  | [], a, b, h, u, h1, h2 => h.1 u h1 (by simpa using h2)")
    w("  | c :: l, a, b, h, u, h1, h2 => by")
    w("      rcases le_or_gt u b with hb | hb")
    w("      · exact h.1 u h1 hb")
    w("      · exact CoverOK.spec l b c h.2 u hb.le (by simpa using h2)")
    w("")


def write_cover_all(w, boxes):
    w("theorem cover_all : CoverOK gZ A0 0 [" + ", ".join(lean_q(b["u1"]) for b in boxes) + "] := by")
    w("  simp only [CoverOK]")
    w("  exact ⟨" + ", ".join(f"box{i}" for i in range(len(boxes))) + ", trivial⟩")
    w("")
    w("theorem gZ_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ CBu) : gZ u ≤ A0 :=")
    w("  CoverOK.spec [" + ", ".join(lean_q(b["u1"]) for b in boxes[1:]) + "] 0 " + lean_q(boxes[0]["u1"]))
    w("    cover_all u h0 (le_of_le_of_eq h1 (by unfold CBu; rfl))")
    w("")


def write_lemmaU_lean(path, C, A0, boxes, anchors):
    L = []
    w = L.append
    w("import Goldbach.Cert.BoxN0")
    w("")
    w("/-!")
    w("# Certificate N26: the constant `a₀` of Lemma U (Rev. 1) (Phase 5, step 2b)")
    w("")
    w("**Generated file** — produced by `code/numerics/cert_box_2b.py` (do not edit by hand).")
    w("")
    w("`code/notes/lemmas_4c_part3.md` §5R (Lemma U (Rev. 1)): with `n₁ = 1/π`, `n₀^{D1}`, `n₀^ζ` of")
    w(f"`Goldbach.Cert.BoxN0`, `κ = {KAP}`, `λ = 667/1250`, `N_* = 64670000000000`,")
    w("`κ_- = κ − N_*^{−1/2}`, `c̄ = 2πλ/κ_-²`,")
    w("`a₀ = (κλ)^{1/2} max{ max_{[0,c̄]} φ₀⁺, (1+c̄²)^{−1/4} max(b_A^ζ + (1+c̄) b_B^ζ(c̄)⁺, b_A⁺ + (1+c̄) b_B(c̄)⁺) }`.")
    w("Proved: both entries are `≤ A0 = " + lean_qb(A0) + "` (`a0_segment_le`, `a0_curve_le`), i.e. `a₀ ≤ A0`.")
    w("")
    w("Method: `φ₀ = (1+u²)^{−1/4} · max(ζ-branch, D1-branch)`; the D1 branch is `≤` the ζ branch")
    w("(`log κ ≤ 0`, `n₀^{D1} ≤ n₀^ζ`). On a box `[u₀,u₁]` the ζ numerator is nondecreasing and")
    w("`(1+u²)^{−1/4}` is nonincreasing, so `φ₀ ≤ num(u₁)/r` with `r⁴ ≤ 1+u₀²`; `log(κ(e+1+u₁))` is")
    w("bounded by the tangent line at a rational anchor `a` with a Taylor-certified `log a ≤ L_a`")
    w(f"(`box_le`). {len(boxes)} boxes cover `[0, c̄_u]`, `c̄ ≤ c̄_u = {lean_qb(C['cbar_u'])}`; {len(anchors)} anchors.")
    w("-/")
    w("")
    w("namespace Goldbach.Cert.Box")
    w("")
    w("open Real")
    w("")
    if PROFILE:
        w("set_option profiler true")
        w("")
    w("/-! ## Definitions (§5R, verbatim) -/")
    w("")
    write_param_defs(w)
    w("/-- `b_A^ζ`. -/")
    w("noncomputable def bAz : ℝ := sqrt π * n0Zeta +")
    w("  sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π + n0Zeta / exp 1)")
    w("/-- `b_B^ζ(u)`. -/")
    w("noncomputable def bBz (u : ℝ) : ℝ :=")
    w("  sqrt (π / 2) * (1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π + n0Zeta / exp 1)")
    w("/-- `b_A` (D1 part). -/")
    w("noncomputable def bAd : ℝ := sqrt π * n0D1 * (1 + log kapU) +")
    w("  sqrt (2 / π) * (1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π + n0D1 / exp 1)")
    w("/-- `b_B(u)` (D1 part). -/")
    w("noncomputable def bBd (u : ℝ) : ℝ :=")
    w("  sqrt (π / 2) * (1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π + n0D1 / exp 1)")
    w("/-- `φ₀(u)` of Lemma U (Rev. 1). -/")
    w("noncomputable def phi0 (u : ℝ) : ℝ :=")
    w("  w4 u * max (bAz + (1 + u) * bBz u) (bAd + (1 + u) * bBd u)")
    w("/-- The curve entry of `a₀` (without the factor `(κλ)^{1/2}`). -/")
    w("noncomputable def curve0 : ℝ :=")
    w("  w4 cbarU * max (bAz + (1 + cbarU) * max 0 (bBz cbarU))")
    w("    (max 0 bAd + (1 + cbarU) * max 0 (bBd cbarU))")
    w("")
    w("theorem w4_eq_rpow (u : ℝ) : (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) = w4 u := by")
    w("  have h0 : 0 ≤ 1 + u ^ 2 := by positivity")
    w("  unfold w4")
    w("  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0, Real.rpow_neg h0, one_div]")
    w("  norm_num")
    w("")
    w("/-! ## Rational enclosures of the constants -/")
    w("")
    nm = {"N1u": "N1u", "Eu": "Eu", "EIu": "EIu", "SPIu": "SPIu", "S2Pu": "S2Pu", "SP2u": "SP2u",
          "SKLu": "SKLu", "LEPu": "LEPu", "BAZu": "BAZu", "cbar_u": "CBu"}
    for k, v in nm.items():
        w(f"noncomputable def {v} : ℝ := {lean_qb(C[k])}")
    w(f"noncomputable def A0 : ℝ := {lean_qb(A0)}")
    w("")
    w("theorem N1u_ge : 1 / π ≤ N1u := by")
    w("  have := one_div_pi_le; unfold N1u; norm_num at this ⊢; linarith")
    w("theorem Eu_ge : exp 1 ≤ Eu := by")
    w("  have := e_hi; unfold Eu; norm_num at this ⊢; linarith")
    w("theorem EIu_ge : 1 / exp 1 ≤ EIu := by")
    w("  have h := e_lo")
    w("  rw [div_le_iff₀ (exp_pos 1)]")
    w("  unfold EIu; norm_num at h ⊢; nlinarith")
    w("theorem SPIu_ge : sqrt π ≤ SPIu := by")
    w("  rw [Real.sqrt_le_left (by unfold SPIu; norm_num)]")
    w("  have := pi_hi; unfold SPIu; norm_num at this ⊢; linarith")
    w("theorem S2Pu_ge : sqrt (2 / π) ≤ S2Pu := by")
    w("  rw [Real.sqrt_le_left (by unfold S2Pu; norm_num)]")
    w("  have h := one_div_pi_le")
    w("  have : 2 / π = 2 * (1 / π) := by ring")
    w("  rw [this]; unfold S2Pu; norm_num at h ⊢; nlinarith")
    w("theorem SP2u_ge : sqrt (π / 2) ≤ SP2u := by")
    w("  rw [Real.sqrt_le_left (by unfold SP2u; norm_num)]")
    w("  have := pi_hi; unfold SP2u; norm_num at this ⊢; linarith")
    w("theorem SKLu_ge : sqrt (kapU * lamU) ≤ SKLu := by")
    w("  rw [Real.sqrt_le_left (by unfold SKLu; norm_num)]")
    w("  unfold SKLu kapU lamU; norm_num")
    w("theorem LEPu_ge : log (exp 1 + 2 / π) ≤ LEPu := by")
    w("  have h1 : exp 1 + 2 / π ≤ Eu + 2 * N1u := by")
    w("    have := Eu_ge; have := N1u_ge")
    w("    have : 2 / π = 2 * (1 / π) := by ring")
    w("    linarith")
    w("  have h2 : log (Eu + 2 * N1u) ≤ LEPu := by")
    w(f"    apply log_le_of_le_expLo (by unfold Eu N1u; norm_num) (by unfold LEPu; norm_num) {C['LEP_n']} {C['LEP_m']} (by norm_num)")
    w("    unfold Eu N1u LEPu")
    w("    simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
    w("    norm_num")
    w("  exact (log_le_log (by positivity) h1).trans h2")
    w("")
    w("theorem log_kapU_neg : log kapU ≤ 0 := by")
    w("  unfold kapU; exact (log_nonpos (by norm_num) (by norm_num))")
    w("")
    w("theorem bBz_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bBz u := by")
    w("  unfold bBz")
    w("  have he := e_gt_27")
    w("  have hl : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by")
    w("    apply log_nonneg; unfold kapU; nlinarith")
    w("  have hpi := pi_pos")
    w("  have : 0 ≤ n0Zeta / exp 1 := by unfold n0Zeta; positivity")
    w("  positivity")
    w("")
    w("theorem bAz_nonneg : 0 ≤ bAz := by")
    w("  unfold bAz")
    w("  have he := e_gt_27")
    w("  have hpi := pi_pos")
    w("  have h2p : (0 : ℝ) < 2 / π := by positivity")
    w("  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)")
    w("  have : 0 ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  positivity")
    w("")
    w("theorem bAz_le : bAz ≤ BAZu := by")
    w("  have hpi := pi_pos")
    w("  have h1 := SPIu_ge; have h2 := S2Pu_ge; have h3 := N1u_ge; have h4 := LEPu_ge")
    w("  have h5 := EIu_ge")
    w("  have he := e_gt_27")
    w("  have h2p : (0 : ℝ) < 2 / π := by positivity")
    w("  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)")
    w("  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  have hin : 1 / π * log (exp 1 + 2 / π) + 1 / π + n0Zeta / exp 1 ≤")
    w("      N1u * LEPu + N1u + n0Zeta * EIu := by")
    w("    have a1 : 1 / π * log (exp 1 + 2 / π) ≤ N1u * LEPu :=")
    w("      mul_le_mul h3 h4 hl (by unfold N1u; norm_num)")
    w("    have a2 : n0Zeta / exp 1 ≤ n0Zeta * EIu := by")
    w("      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h5 hn")
    w("    linarith")
    w("  have hin0 : 0 ≤ 1 / π * log (exp 1 + 2 / π) + 1 / π + n0Zeta / exp 1 := by positivity")
    w("  have b1 : sqrt π * n0Zeta ≤ SPIu * n0Zeta := mul_le_mul_of_nonneg_right h1 hn")
    w("  have b2 : sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π + n0Zeta / exp 1) ≤")
    w("      S2Pu * (N1u * LEPu + N1u + n0Zeta * EIu) :=")
    w("    mul_le_mul h2 hin hin0 (by unfold S2Pu; norm_num)")
    w("  have b3 : SPIu * n0Zeta + S2Pu * (N1u * LEPu + N1u + n0Zeta * EIu) ≤ BAZu := by")
    w("    unfold SPIu n0Zeta S2Pu N1u LEPu EIu BAZu; norm_num")
    w("  unfold bAz; linarith")
    w("")
    w("theorem bAd_le_bAz : bAd ≤ bAz := by")
    w("  have hpi := pi_pos")
    w("  have hk := log_kapU_neg")
    w("  have he := exp_pos 1")
    w("  have hD : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num")
    w("  have hDZ : n0D1 ≤ n0Zeta := by unfold n0D1 n0Zeta; norm_num")
    w("  have hs := Real.sqrt_nonneg π")
    w("  have hs2 := Real.sqrt_nonneg (2 / π)")
    w("  have c1 : n0D1 * (1 + log kapU) ≤ n0Zeta := by nlinarith")
    w("  have c2 : 1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π + n0D1 / exp 1 ≤")
    w("      1 / π * log (exp 1 + 2 / π) + 1 / π + n0Zeta / exp 1 := by")
    w("    have : 1 / π * log kapU ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk")
    w("    have : n0D1 / exp 1 ≤ n0Zeta / exp 1 := div_le_div_of_nonneg_right hDZ he.le")
    w("    nlinarith")
    w("  unfold bAd bAz")
    w("  have := mul_le_mul_of_nonneg_left c1 hs")
    w("  have := mul_le_mul_of_nonneg_left c2 hs2")
    w("  nlinarith")
    w("")
    w("theorem bBd_le_bBz (u : ℝ) : bBd u ≤ bBz u := by")
    w("  have hDZ : n0D1 ≤ n0Zeta := by unfold n0D1 n0Zeta; norm_num")
    w("  have : n0D1 / exp 1 ≤ n0Zeta / exp 1 := div_le_div_of_nonneg_right hDZ (exp_pos 1).le")
    w("  unfold bBd bBz")
    w("  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)")
    w("")
    w("/-- The ζ branch dominates: `φ₀(u) = w4(u) (b_A^ζ + (1+u) b_B^ζ(u))` for `u ≥ 0`. -/")
    w("theorem phi0_eq {u : ℝ} (hu : 0 ≤ u) : phi0 u = w4 u * (bAz + (1 + u) * bBz u) := by")
    w("  unfold phi0")
    w("  rw [max_eq_left]")
    w("  have := bAd_le_bAz; have := bBd_le_bBz u")
    w("  nlinarith")
    w("")
    w("theorem w4_pos (u : ℝ) : 0 < w4 u := by")
    w("  unfold w4; have : 0 < sqrt (sqrt (1 + u ^ 2)) := by positivity")
    w("  positivity")
    w("")
    write_cbar_le(w, C)
    w("/-! ## The generic box lemma -/")
    w("")
    w("/-- On `[u₀,u₁] ⊆ [0,∞)`: `(κλ)^{1/2} w4(u)(b_A^ζ + (1+u) b_B^ζ(u)) ≤ A0`, given rational side")
    w("conditions: `r⁴ ≤ 1+u₀²`; anchor `log a ≤ L_a`; and the final rational inequality. -/")
    w("theorem box_le {u0 u1 r a La : ℝ} (h0 : 0 ≤ u0) (hr : 0 < r) (hr4 : r ^ 4 ≤ 1 + u0 ^ 2)")
    w("    (ha : 0 < a) (hLa : log a ≤ La)")
    w("    (hell : 0 ≤ La + kapU * (Eu + 1 + u1) / a - 1)")
    w("    (hfin : SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * (La + kapU * (Eu + 1 + u1) / a - 1) +")
    w("      N1u + n0Zeta * EIu))) / r) ≤ A0) :")
    w("    ∀ u, u0 ≤ u → u ≤ u1 → sqrt (kapU * lamU) * (w4 u * (bAz + (1 + u) * bBz u)) ≤ A0 := by")
    w("  intro u hu0 hu1")
    w("  have hu : 0 ≤ u := h0.trans hu0")
    w("  have hpi := pi_pos")
    w("  have he := e_gt_27")
    w("  set ell := La + kapU * (Eu + 1 + u1) / a - 1 with hell_def")
    w("  -- log bound")
    w("  have hx : 0 < kapU * (exp 1 + 1 + u) := by")
    w("    unfold kapU; exact mul_pos (by norm_num) (by linarith [exp_pos 1])")
    w("  have hlog : log (kapU * (exp 1 + 1 + u)) ≤ ell := by")
    w("    have h1 : log (kapU * (exp 1 + 1 + u)) ≤ log (kapU * (Eu + 1 + u1)) := by")
    w("      apply log_le_log hx")
    w("      have := Eu_ge; unfold kapU; nlinarith")
    w("    have hu1 : 0 ≤ u1 := by linarith")
    w("    have h2 := log_le_tangent (by unfold kapU Eu; positivity : 0 < kapU * (Eu + 1 + u1)) ha")
    w("    rw [hell_def]; linarith")
    w("  have hN1 := N1u_ge")
    w("  have hEI := EIu_ge")
    w("  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  have hlpos : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by")
    w("    apply log_nonneg; unfold kapU; nlinarith")
    w("  have hin : 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π + n0Zeta / exp 1 ≤")
    w("      N1u * ell + N1u + n0Zeta * EIu := by")
    w("    have a1 : 1 / π * log (kapU * (exp 1 + 1 + u)) ≤ N1u * ell :=")
    w("      mul_le_mul hN1 hlog hlpos (by unfold N1u; norm_num)")
    w("    have a2 : n0Zeta / exp 1 ≤ n0Zeta * EIu := by")
    w("      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hEI hn")
    w("    linarith")
    w("  have hin0 : 0 ≤ 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π + n0Zeta / exp 1 := by")
    w("    positivity")
    w("  have hI0 : 0 ≤ N1u * ell + N1u + n0Zeta * EIu := hin0.trans hin")
    w("  have hB : bBz u ≤ SP2u * (N1u * ell + N1u + n0Zeta * EIu) := by")
    w("    unfold bBz; exact mul_le_mul SP2u_ge hin hin0 (by unfold SP2u; norm_num)")
    w("  have hB0 := bBz_nonneg hu")
    w("  have hnum : bAz + (1 + u) * bBz u ≤")
    w("      BAZu + (1 + u1) * (SP2u * (N1u * ell + N1u + n0Zeta * EIu)) := by")
    w("    have := bAz_le")
    w("    have : (1 + u) * bBz u ≤ (1 + u1) * (SP2u * (N1u * ell + N1u + n0Zeta * EIu)) :=")
    w("      mul_le_mul (by linarith) hB hB0 (by linarith)")
    w("    linarith")
    w("  have hnum0 : 0 ≤ bAz + (1 + u) * bBz u := by")
    w("    have := bAz_nonneg; positivity")
    w("  -- weight bound")
    w("  have hw : w4 u ≤ 1 / r := by")
    w("    unfold w4")
    w("    apply one_div_le_one_div_of_le hr")
    w("    apply Real.le_sqrt_of_sq_le")
    w("    apply Real.le_sqrt_of_sq_le")
    w("    have : r ^ 4 = (r ^ 2) ^ 2 := by ring")
    w("    nlinarith")
    w("  have hw0 := (w4_pos u).le")
    w("  have hprod : w4 u * (bAz + (1 + u) * bBz u) ≤")
    w("      (BAZu + (1 + u1) * (SP2u * (N1u * ell + N1u + n0Zeta * EIu))) / r := by")
    w("    rw [div_eq_mul_one_div, mul_comm _ (1 / r)]")
    w("    exact mul_le_mul hw hnum hnum0 (by positivity)")
    w("  have hsk := SKLu_ge")
    w("  have hsk0 := Real.sqrt_nonneg (kapU * lamU)")
    w("  have hP0 : 0 ≤ w4 u * (bAz + (1 + u) * bBz u) := mul_nonneg hw0 hnum0")
    w("  calc sqrt (kapU * lamU) * (w4 u * (bAz + (1 + u) * bBz u))")
    w("      ≤ SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * ell + N1u + n0Zeta * EIu))) / r) :=")
    w("        mul_le_mul hsk hprod hP0 (by unfold SKLu; norm_num)")
    w("    _ ≤ A0 := hfin")
    w("")
    write_cover_ok(w)
    # anchors
    w("/-! ## Anchors (Taylor-certified upper bounds of `log a`) -/")
    w("")
    for i, (a, La, n, m) in enumerate(anchors):
        w(f"theorem anchor{i} : log {lean_q(a)} ≤ {lean_q(La)} := by")
        w(f"  apply log_le_of_le_expLo (by norm_num) (by norm_num) {n} {m} (by norm_num)")
        w("  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
        w("  norm_num")
        w("")
    w("/-! ## Boxes -/")
    w("")
    w("/-- The ζ-branch function bounded by the boxes. -/")
    w("noncomputable def gZ (u : ℝ) : ℝ := sqrt (kapU * lamU) * (w4 u * (bAz + (1 + u) * bBz u))")
    w("")
    for i, b in enumerate(boxes):
        a, La, n, m = anchors[b["anchor"]]
        w(f"theorem box{i} : ∀ u, {lean_q(b['u0'])} ≤ u → u ≤ {lean_q(b['u1'])} → gZ u ≤ A0 := by")
        w(f"  intro u h1 h2")
        w(f"  refine box_le (u0 := {lean_q(b['u0'])}) (u1 := {lean_q(b['u1'])}) (r := {lean_q(b['r'])})")
        w(f"    (a := {lean_q(a)}) (La := {lean_q(La)}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        w(f"    anchor{b['anchor']} ?_ ?_ u h1 h2")
        w("  · unfold kapU Eu; norm_num")
        w("  · unfold SKLu BAZu SP2u N1u kapU Eu n0Zeta EIu A0; norm_num")
        w("")
    write_cover_all(w, boxes)
    w("/-! ## N26: `a₀ ≤ A0` -/")
    w("")
    w("/-- Segment entry: `(κλ)^{1/2} φ₀(u)⁺ ≤ A0` for `0 ≤ u ≤ c̄`. -/")
    w("theorem a0_segment_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ cbarU) :")
    w("    sqrt (kapU * lamU) * max 0 (phi0 u) ≤ A0 := by")
    w("  have hc := cbar_le")
    w("  rw [phi0_eq h0]")
    w("  have hP0 : 0 ≤ w4 u * (bAz + (1 + u) * bBz u) := by")
    w("    have := bAz_nonneg; have := bBz_nonneg h0; have := (w4_pos u).le; positivity")
    w("  rw [max_eq_right hP0]")
    w("  exact gZ_le h0 (h1.trans hc)")
    w("")
    w("/-- Curve entry: `(κλ)^{1/2} (1+c̄²)^{−1/4} max(…) ≤ A0`. -/")
    w("theorem a0_curve_le : sqrt (kapU * lamU) * curve0 ≤ A0 := by")
    w("  have hc0 : 0 ≤ cbarU := by unfold cbarU lamU; have := pi_pos; positivity")
    w("  have hB0 := bBz_nonneg hc0")
    w("  have hA0 := bAz_nonneg")
    w("  have hm : max (bAz + (1 + cbarU) * max 0 (bBz cbarU))")
    w("      (max 0 bAd + (1 + cbarU) * max 0 (bBd cbarU)) = bAz + (1 + cbarU) * bBz cbarU := by")
    w("    rw [max_eq_right hB0]")
    w("    apply max_eq_left")
    w("    have h1 : max 0 bAd ≤ bAz := max_le hA0 bAd_le_bAz")
    w("    have h2 : max 0 (bBd cbarU) ≤ bBz cbarU := max_le hB0 (bBd_le_bBz cbarU)")
    w("    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + cbarU)")
    w("    linarith")
    w("  unfold curve0")
    w("  rw [hm]")
    w("  exact gZ_le hc0 cbar_le")
    w("")
    w("end Goldbach.Cert.Box")
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")


# ------------------------------------------------------------------ 2♮. N26♮: Lemma U♮ a0 kutulari (Surum 1.3)
# lemmas_4c_part4.md §4: phi0♮(u) = (1+u^2)^{-1/4}[(1+u) bB♮(u) + max(bAz♮ + d_{n0z}(u), bA♮ + d_{n0D1}(u))],
# d_n(u) = sqrt(pi/2) n log(1 + (1+u)/e) = sqrt(pi/2) n (log(e+1+u) - 1). zeta dali baskin (log kappa <= 0, n0D1 <= n0z).
# Kutu [u0,u1]: pay artan, agirlik azalan -> phi0♮ <= Num(u1)/r, r^4 <= 1+u0^2;
# Num(u1) <= BAZu + (1+u1) SP2u (N1u (LKu + ell) + N1u) + SP2u n0z (ell - 1),
# log(e+1+u) <= log(Eu+1+u1) <= ell := La + (Eu+1+u1)/a - 1 (teget, capa a, log a <= La), log kappa <= LKu.
def a0_constants_natural():
    C = {}
    d = 16
    C["N1u"] = ceil_r(1 / PI_LO, d)
    C["Eu"] = ceil_r(E_HI, d)
    C["EIu"] = ceil_r(1 / E_LO, d)

    def sqrt_up(x):
        s = ceil_r(F(int(mp.floor(mp.sqrt(mpf(x)) * 10 ** d)), 10 ** d), d) + F(1, 10 ** d)
        assert s * s >= x
        return s

    C["SPIu"] = sqrt_up(PI_HI)
    C["S2Pu"] = sqrt_up(2 / PI_LO)
    C["SP2u"] = sqrt_up(PI_HI / 2)
    C["SKLu"] = sqrt_up(KAP * LAM)
    xlep = C["Eu"] + 2 * C["N1u"]
    C["LEPu"], C["LEP_n"], C["LEP_m"] = logU(xlep, 14)
    x2pe = 1 + 2 * C["N1u"] * C["EIu"]
    C["L2PEu"], C["L2PE_n"], C["L2PE_m"] = logU(x2pe, 14)
    Lk, n, m = logL(1 / KAP, 14)          # Lk <= log(1/kappa)  =>  log kappa <= -Lk
    assert Lk / n <= 1
    C["LKu"], C["LK_L"], C["LK_n"], C["LK_m"] = -Lk, Lk, n, m
    C["BAZu"] = ceil_r(C["SPIu"] * N0Z + C["S2Pu"] * (C["N1u"] * C["LEPu"] + C["N1u"])
                       + C["SP2u"] * N0Z * C["L2PEu"], 14)
    s0 = isqrt(NSTAR)
    assert s0 * s0 <= NSTAR
    C["s0"] = F(s0)
    km = KAP - F(1, s0)
    assert km > 0
    C["cbar_u"] = ceil_r(2 * PI_HI * LAM / (km * km), 12)
    assert KAP * (E_LO + 1) > 1          # => bB♮(u) >= 0 for u >= 0
    assert KAP < 1                       # => log kappa <= 0 (zeta dali baskin)
    return C


def num_bound_natural(C, u1, a, La):
    x = C["Eu"] + 1 + u1
    ell = La + x / a - 1
    num = (C["BAZu"] + (1 + u1) * (C["SP2u"] * (C["N1u"] * (C["LKu"] + ell) + C["N1u"]))
           + C["SP2u"] * N0Z * (ell - 1))
    return C["SKLu"] * num, ell


def a0_boxes_natural(C, A0, log):
    anchors = []
    boxes = []
    u0 = F(0)
    cb = C["cbar_u"]
    while u0 < cb:
        r = r_lo(u0)

        def ok(u1, anc):
            nb, ell = num_bound_natural(C, u1, anc[0], anc[1])
            return nb / r <= A0

        def new_anchor(u1):
            a = floor_r(C["Eu"] + 1 + u1, 6)
            La, n, m = logU(a, 13)
            return (a, La, n, m)

        def best_u1(anc):
            if ok(cb, anc):
                return cb
            lo, hi = u0, cb
            if not ok(lo + F(1, 10 ** 9), anc):
                return None
            for _ in range(60):
                mid = floor_r((lo + hi) / 2, 10)
                if mid <= lo:
                    break
                if ok(mid, anc):
                    lo = mid
                else:
                    hi = mid
            return lo

        cand = []
        for anc in anchors:
            u1 = best_u1(anc)
            if u1 is not None and u1 > u0:
                cand.append((u1, anc))
        guess = max([c[0] for c in cand], default=min(cb, u0 + 1))
        for _ in range(3):
            anc = new_anchor(guess)
            u1 = best_u1(anc)
            if u1 is None or u1 <= u0:
                anc = new_anchor(u0)
                u1 = best_u1(anc)
            if u1 is None or u1 <= u0:
                break
            cand.append((u1, anc))
            guess = u1
        if not cand:
            raise RuntimeError(f"a0♮ kutusu bulunamadi u0={float(u0)} (A0 cok siki)")
        u1, anc = max(cand, key=lambda c: c[0])
        if anc not in anchors:
            anchors.append(anc)
        boxes.append({"u0": u0, "u1": u1, "r": r, "anchor": anchors.index(anc)})
        u0 = u1
        if len(boxes) > 5000:
            raise RuntimeError("cok fazla kutu")
    for b in boxes:  # son kontrol (kesin)
        a, La, n, m = anchors[b["anchor"]]
        assert b["r"] > 0 and b["r"] ** 4 <= 1 + b["u0"] ** 2
        assert a <= expLo(La, n, m)
        nb, ell = num_bound_natural(C, b["u1"], a, La)
        assert nb / b["r"] <= A0
    return boxes, anchors


def phi0_natural_mp(u):
    """phi0♮(u) (mpmath, yalniz tani: kutu ust sinirinin gercek maksimuma uzakligi)."""
    pi, e = mp.pi, mp.e
    n1, kap, nz, nd = 1 / pi, mpf(KAP), mpf(N0Z), mpf(N0D1)
    sp2, s2p, spi = mp.sqrt(pi / 2), mp.sqrt(2 / pi), mp.sqrt(pi)
    L2PE = mp.log(1 + 2 / (pi * e))
    bAz = spi * nz + s2p * (n1 * mp.log(e + 2 / pi) + n1) + sp2 * nz * L2PE
    bAd = spi * nd * (1 + mp.log(kap)) + s2p * (n1 * (mp.log(kap) + mp.log(e + 2 / pi)) + n1) + sp2 * nd * L2PE
    bB = sp2 * (n1 * mp.log(kap * (e + 1 + u)) + n1)
    dz = sp2 * nz * mp.log(1 + (1 + u) / e)
    dd = sp2 * nd * mp.log(1 + (1 + u) / e)
    return (1 + u * u) ** (-mp.mpf(1) / 4) * ((1 + u) * bB + max(bAz + dz, bAd + dd))


def write_lemmaU_lean_natural(path, C, A0, boxes, anchors):
    L = []
    w = L.append
    q = lean_qb
    w("import Goldbach.Cert.BoxN0")
    w("")
    w("/-!")
    w("# Certificate N26♮: the constant `a₀♮` of Lemma U♮ (Sürüm 1.3)")
    w("")
    w("**Generated file** — produced by `code/numerics/cert_box_2b.py --params 1.3` (do not edit by hand).")
    w("")
    w("`code/notes/lemmas_4c_part4.md` §4 (Lemma U♮, with the sharp zero-sum majorant A6♮ of §2): with")
    w("`n₁ = 1/π`, `n₀^{D1}`, `n₀^ζ` of `Goldbach.Cert.BoxN0`, `κ = " + str(KAP) + "`, `λ = 667/1250`,")
    w("`N_* = 64670000000000`, `κ_- = κ − N_*^{−1/2}`, `c̄ = 2πλ/κ_-²`, `𝔡_n(u) = √(π/2) n log(1 + (1+u)/e)`,")
    w("`b_A♮ = √π n₀^{D1}(1 + log κ) + √(2/π)(n₁(log κ + log(e + 2/π)) + n₁) + √(π/2) n₀^{D1} log(1 + 2/(πe))`,")
    w("`b_A^{ζ♮} = √π n₀^ζ + √(2/π)(n₁ log(e + 2/π) + n₁) + √(π/2) n₀^ζ log(1 + 2/(πe))`,")
    w("`b_B♮(u) = √(π/2)(n₁ log(κ(e+1+u)) + n₁)`,")
    w("`φ₀♮(u) = (1+u²)^{−1/4}[(1+u) b_B♮(u) + max(b_A^{ζ♮} + 𝔡_{n₀^ζ}(u), b_A♮ + 𝔡_{n₀^{D1}}(u))]`,")
    w("`a₀♮ = (κλ)^{1/2} max{ max_{[0,c̄]} (φ₀♮)⁺, a₀^{♮,curve} }`, where")
    w("`a₀^{♮,curve} = (1+c̄²)^{−1/4}[(1+c̄)[b_B♮(c̄)]⁺ + max(b_A^{ζ♮} + 𝔡_{n₀^ζ}(c̄), [b_A♮]⁺ + 𝔡_{n₀^{D1}}(c̄))]`.")
    w("Proved: both entries are `≤ A0 = " + q(A0) + "` (`a0_segment_le`, `a0_curve_le`), i.e. `a₀♮ ≤ A0`.")
    w("The names `phi0`, `curve0`, `a0_segment_le`, `a0_curve_le` are those of the Sürüm 1.1 file (Lemma U (Rev. 1));")
    w("their content is now the ♮ form. Sürüm 1.1 (geçersiz, Sürüm 1.3): `κ = 937/2000`, `φ₀` of `lemmas_4c_part3.md`")
    w("§5R, `A0 = 102757/10000` (archived; `results/faz5_step2b/20261127-001110`).")
    w("")
    w("Method (no assumption on where the maximum of `φ₀♮` lies — it is interior, near `u ≈ 0.34`): the D1 branch")
    w("is `≤` the ζ branch (`log κ ≤ 0`, `n₀^{D1} ≤ n₀^ζ`, `𝔡_n` nondecreasing in `n`). On a box `[u₀,u₁]` the ζ")
    w("numerator `(1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u)` is nondecreasing and `(1+u²)^{−1/4}` is nonincreasing, so")
    w("`φ₀♮ ≤ num(u₁)/r` with `r⁴ ≤ 1+u₀²`; `log(e+1+u₁)` is bounded by the tangent line at a rational anchor `a`")
    w("with a Taylor-certified `log a ≤ L_a`, and `log κ ≤ LKu` (`box_le`). " + str(len(boxes)) + " boxes cover `[0, c̄_u]`,")
    w("`c̄ ≤ c̄_u = " + q(C["cbar_u"]) + "`; " + str(len(anchors)) + " anchors.")
    w("-/")
    w("")
    w("namespace Goldbach.Cert.Box")
    w("")
    w("open Real")
    w("")
    w("/-! ## Definitions (`lemmas_4c_part4.md` §4, verbatim) -/")
    w("")
    write_param_defs(w)
    w("/-- `𝔡_n(u) = √(π/2) · n · log(1 + (1+u)/e)` (`lemmas_4c_part4.md` §2). -/")
    w("noncomputable def dN (n u : ℝ) : ℝ := sqrt (π / 2) * n * log (1 + (1 + u) / exp 1)")
    w("/-- `b_A^{ζ♮}`. -/")
    w("noncomputable def bAzN : ℝ := sqrt π * n0Zeta + sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π) +")
    w("  sqrt (π / 2) * n0Zeta * log (1 + 2 / (π * exp 1))")
    w("/-- `b_A♮` (D1 part). -/")
    w("noncomputable def bAdN : ℝ := sqrt π * n0D1 * (1 + log kapU) +")
    w("  sqrt (2 / π) * (1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π) +")
    w("  sqrt (π / 2) * n0D1 * log (1 + 2 / (π * exp 1))")
    w("/-- `b_B♮(u)` (the same for both branches). -/")
    w("noncomputable def bBN (u : ℝ) : ℝ := sqrt (π / 2) * (1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π)")
    w("/-- `φ₀♮(u)` of Lemma U♮. -/")
    w("noncomputable def phi0 (u : ℝ) : ℝ :=")
    w("  w4 u * ((1 + u) * bBN u + max (bAzN + dN n0Zeta u) (bAdN + dN n0D1 u))")
    w("/-- The curve entry `a₀^{♮,curve}` (without the factor `(κλ)^{1/2}`). -/")
    w("noncomputable def curve0 : ℝ :=")
    w("  w4 cbarU * ((1 + cbarU) * max 0 (bBN cbarU) +")
    w("    max (bAzN + dN n0Zeta cbarU) (max 0 bAdN + dN n0D1 cbarU))")
    w("")
    w("theorem w4_eq_rpow (u : ℝ) : (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) = w4 u := by")
    w("  have h0 : 0 ≤ 1 + u ^ 2 := by positivity")
    w("  unfold w4")
    w("  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0, Real.rpow_neg h0, one_div]")
    w("  norm_num")
    w("")
    w("/-- `𝔡_n(u) = √(π/2) n (log(e+1+u) − 1)` for `u ≥ 0`. -/")
    w("theorem dN_eq (n : ℝ) {u : ℝ} (hu : 0 ≤ u) :")
    w("    dN n u = sqrt (π / 2) * n * (log (exp 1 + 1 + u) - 1) := by")
    w("  have he := exp_pos 1")
    w("  have h1 : 1 + (1 + u) / exp 1 = (exp 1 + 1 + u) / exp 1 := by field_simp; ring")
    w("  unfold dN")
    w("  rw [h1, log_div (by linarith) he.ne', log_exp]")
    w("")
    w("/-! ## Rational enclosures of the constants -/")
    w("")
    nm = {"N1u": "N1u", "Eu": "Eu", "EIu": "EIu", "SPIu": "SPIu", "S2Pu": "S2Pu", "SP2u": "SP2u",
          "SKLu": "SKLu", "LEPu": "LEPu", "L2PEu": "L2PEu", "LKu": "LKu", "BAZu": "BAZu", "cbar_u": "CBu"}
    for k, v in nm.items():
        w(f"noncomputable def {v} : ℝ := {q(C[k])}")
    w(f"noncomputable def A0 : ℝ := {q(A0)}")
    w("")
    w("theorem N1u_ge : 1 / π ≤ N1u := by")
    w("  have := one_div_pi_le; unfold N1u; norm_num at this ⊢; linarith")
    w("theorem Eu_ge : exp 1 ≤ Eu := by")
    w("  have := e_hi; unfold Eu; norm_num at this ⊢; linarith")
    w("theorem EIu_ge : 1 / exp 1 ≤ EIu := by")
    w("  have h := e_lo")
    w("  rw [div_le_iff₀ (exp_pos 1)]")
    w("  unfold EIu; norm_num at h ⊢; nlinarith")
    w("theorem SPIu_ge : sqrt π ≤ SPIu := by")
    w("  rw [Real.sqrt_le_left (by unfold SPIu; norm_num)]")
    w("  have := pi_hi; unfold SPIu; norm_num at this ⊢; linarith")
    w("theorem S2Pu_ge : sqrt (2 / π) ≤ S2Pu := by")
    w("  rw [Real.sqrt_le_left (by unfold S2Pu; norm_num)]")
    w("  have h := one_div_pi_le")
    w("  have : 2 / π = 2 * (1 / π) := by ring")
    w("  rw [this]; unfold S2Pu; norm_num at h ⊢; nlinarith")
    w("theorem SP2u_ge : sqrt (π / 2) ≤ SP2u := by")
    w("  rw [Real.sqrt_le_left (by unfold SP2u; norm_num)]")
    w("  have := pi_hi; unfold SP2u; norm_num at this ⊢; linarith")
    w("theorem SKLu_ge : sqrt (kapU * lamU) ≤ SKLu := by")
    w("  rw [Real.sqrt_le_left (by unfold SKLu; norm_num)]")
    w("  unfold SKLu kapU lamU; norm_num")
    w("theorem LEPu_ge : log (exp 1 + 2 / π) ≤ LEPu := by")
    w("  have h1 : exp 1 + 2 / π ≤ Eu + 2 * N1u := by")
    w("    have := Eu_ge; have := N1u_ge")
    w("    have : 2 / π = 2 * (1 / π) := by ring")
    w("    linarith")
    w("  have h2 : log (Eu + 2 * N1u) ≤ LEPu := by")
    w(f"    apply log_le_of_le_expLo (by unfold Eu N1u; norm_num) (by unfold LEPu; norm_num) {C['LEP_n']} {C['LEP_m']} (by norm_num)")
    w("    unfold Eu N1u LEPu")
    w("    simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
    w("    norm_num")
    w("  exact (log_le_log (by positivity) h1).trans h2")
    w("theorem L2PEu_ge : log (1 + 2 / (π * exp 1)) ≤ L2PEu := by")
    w("  have hpi := pi_pos")
    w("  have he := exp_pos 1")
    w("  have h1 : 1 + 2 / (π * exp 1) ≤ 1 + 2 * N1u * EIu := by")
    w("    have hN := N1u_ge; have hE := EIu_ge")
    w("    have e1 : 2 / (π * exp 1) = 2 * ((1 / π) * (1 / exp 1)) := by field_simp")
    w("    have h0 : 0 ≤ 1 / exp 1 := by positivity")
    w("    have : (1 / π) * (1 / exp 1) ≤ N1u * EIu := mul_le_mul hN hE h0 (by unfold N1u; norm_num)")
    w("    rw [e1]; linarith")
    w("  have h2 : log (1 + 2 * N1u * EIu) ≤ L2PEu := by")
    w(f"    apply log_le_of_le_expLo (by unfold N1u EIu; norm_num) (by unfold L2PEu; norm_num) {C['L2PE_n']} {C['L2PE_m']} (by norm_num)")
    w("    unfold N1u EIu L2PEu")
    w("    simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
    w("    norm_num")
    w("  exact (log_le_log (by positivity) h1).trans h2")
    w("theorem LKu_ge : log kapU ≤ LKu := by")
    w(f"  have h : ({q(C['LK_L'])} : ℝ) ≤ log (1 / kapU) := by")
    w(f"    apply le_log_of_expHi_le (by norm_num) {C['LK_n']} {C['LK_m']} (by norm_num) (by norm_num) (by norm_num)")
    w("    unfold kapU")
    w("    simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
    w("    norm_num")
    w("  have := log_le_neg_of_le_log_inv (by unfold kapU; norm_num) h")
    w("  unfold LKu; linarith")
    w("")
    w("theorem log_kapU_neg : log kapU ≤ 0 := by")
    w("  unfold kapU; exact (log_nonpos (by norm_num) (by norm_num))")
    w("")
    w("theorem L2PE_nonneg : 0 ≤ log (1 + 2 / (π * exp 1)) := by")
    w("  have hpi := pi_pos; have he := exp_pos 1")
    w("  exact log_nonneg (by have : 0 ≤ 2 / (π * exp 1) := (by positivity); linarith)")
    w("")
    w("theorem dN_nonneg {n u : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) : 0 ≤ dN n u := by")
    w("  have he := exp_pos 1")
    w("  have hl : 0 ≤ log (1 + (1 + u) / exp 1) :=")
    w("    log_nonneg (by have : 0 ≤ (1 + u) / exp 1 := (by positivity); linarith)")
    w("  unfold dN; positivity")
    w("")
    w("theorem dN_mono_n {n n' u : ℝ} (hnn : n ≤ n') (hu : 0 ≤ u) : dN n u ≤ dN n' u := by")
    w("  have he := exp_pos 1")
    w("  have hl : 0 ≤ log (1 + (1 + u) / exp 1) :=")
    w("    log_nonneg (by have : 0 ≤ (1 + u) / exp 1 := (by positivity); linarith)")
    w("  unfold dN")
    w("  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnn (Real.sqrt_nonneg _)) hl")
    w("")
    w("theorem bBN_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bBN u := by")
    w("  unfold bBN")
    w("  have he := e_gt_27")
    w("  have hl : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by")
    w("    apply log_nonneg; unfold kapU; nlinarith")
    w("  have hpi := pi_pos")
    w("  positivity")
    w("")
    w("theorem bAzN_nonneg : 0 ≤ bAzN := by")
    w("  unfold bAzN")
    w("  have he := e_gt_27")
    w("  have hpi := pi_pos")
    w("  have h2p : (0 : ℝ) < 2 / π := by positivity")
    w("  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)")
    w("  have hl2 := L2PE_nonneg")
    w("  have : 0 ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  positivity")
    w("")
    w("theorem bAzN_le : bAzN ≤ BAZu := by")
    w("  have hpi := pi_pos")
    w("  have h1 := SPIu_ge; have h2 := S2Pu_ge; have h3 := N1u_ge; have h4 := LEPu_ge")
    w("  have h5 := SP2u_ge; have h6 := L2PEu_ge; have hl2 := L2PE_nonneg")
    w("  have he := e_gt_27")
    w("  have h2p : (0 : ℝ) < 2 / π := by positivity")
    w("  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)")
    w("  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  have hin : 1 / π * log (exp 1 + 2 / π) + 1 / π ≤ N1u * LEPu + N1u := by")
    w("    have a1 : 1 / π * log (exp 1 + 2 / π) ≤ N1u * LEPu :=")
    w("      mul_le_mul h3 h4 hl (by unfold N1u; norm_num)")
    w("    linarith")
    w("  have hin0 : 0 ≤ 1 / π * log (exp 1 + 2 / π) + 1 / π := by positivity")
    w("  have b1 : sqrt π * n0Zeta ≤ SPIu * n0Zeta := mul_le_mul_of_nonneg_right h1 hn")
    w("  have b2 : sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π) ≤ S2Pu * (N1u * LEPu + N1u) :=")
    w("    mul_le_mul h2 hin hin0 (by unfold S2Pu; norm_num)")
    w("  have b3 : sqrt (π / 2) * n0Zeta * log (1 + 2 / (π * exp 1)) ≤ SP2u * n0Zeta * L2PEu :=")
    w("    mul_le_mul (mul_le_mul_of_nonneg_right h5 hn) h6 hl2 (by unfold SP2u n0Zeta; norm_num)")
    w("  have b4 : SPIu * n0Zeta + S2Pu * (N1u * LEPu + N1u) + SP2u * n0Zeta * L2PEu ≤ BAZu := by")
    w("    unfold SPIu n0Zeta S2Pu N1u LEPu SP2u L2PEu BAZu; norm_num")
    w("  unfold bAzN; linarith")
    w("")
    w("theorem bAdN_le_bAzN : bAdN ≤ bAzN := by")
    w("  have hpi := pi_pos")
    w("  have hk := log_kapU_neg")
    w("  have hD : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num")
    w("  have hDZ : n0D1 ≤ n0Zeta := by unfold n0D1 n0Zeta; norm_num")
    w("  have hs := Real.sqrt_nonneg π")
    w("  have hs2 := Real.sqrt_nonneg (2 / π)")
    w("  have hs3 := Real.sqrt_nonneg (π / 2)")
    w("  have hl2 := L2PE_nonneg")
    w("  have c1 : n0D1 * (1 + log kapU) ≤ n0Zeta := by nlinarith")
    w("  have c2 : 1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π ≤")
    w("      1 / π * log (exp 1 + 2 / π) + 1 / π := by")
    w("    have : 1 / π * log kapU ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk")
    w("    nlinarith")
    w("  have c3 : n0D1 * log (1 + 2 / (π * exp 1)) ≤ n0Zeta * log (1 + 2 / (π * exp 1)) :=")
    w("    mul_le_mul_of_nonneg_right hDZ hl2")
    w("  unfold bAdN bAzN")
    w("  have := mul_le_mul_of_nonneg_left c1 hs")
    w("  have := mul_le_mul_of_nonneg_left c2 hs2")
    w("  have := mul_le_mul_of_nonneg_left c3 hs3")
    w("  nlinarith")
    w("")
    w("/-- The ζ branch dominates: `φ₀♮(u) = w4(u) ((1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u))` for `u ≥ 0`. -/")
    w("theorem phi0_eq {u : ℝ} (hu : 0 ≤ u) : phi0 u = w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := by")
    w("  unfold phi0")
    w("  rw [max_eq_left]")
    w("  have h1 := bAdN_le_bAzN")
    w("  have h2 := dN_mono_n (show n0D1 ≤ n0Zeta by unfold n0D1 n0Zeta; norm_num) hu")
    w("  linarith")
    w("")
    w("theorem w4_pos (u : ℝ) : 0 < w4 u := by")
    w("  unfold w4; have : 0 < sqrt (sqrt (1 + u ^ 2)) := by positivity")
    w("  positivity")
    w("")
    write_cbar_le(w, C)
    w("/-! ## The generic box lemma -/")
    w("")
    w("/-- On `[u₀,u₁] ⊆ [0,∞)`: `(κλ)^{1/2} w4(u)((1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u)) ≤ A0`, given rational side")
    w("conditions: `r⁴ ≤ 1+u₀²`; anchor `log a ≤ L_a`; and the final rational inequality. -/")
    w("theorem box_le {u0 u1 r a La : ℝ} (h0 : 0 ≤ u0) (hr : 0 < r) (hr4 : r ^ 4 ≤ 1 + u0 ^ 2)")
    w("    (ha : 0 < a) (hLa : log a ≤ La)")
    w("    (hfin : SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +")
    w("      SP2u * n0Zeta * ((La + (Eu + 1 + u1) / a - 1) - 1)) / r) ≤ A0) :")
    w("    ∀ u, u0 ≤ u → u ≤ u1 →")
    w("      sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u))) ≤ A0 := by")
    w("  intro u hu0 hu1")
    w("  have hu : 0 ≤ u := h0.trans hu0")
    w("  have hpi := pi_pos")
    w("  have he := e_gt_27")
    w("  have he0 := exp_pos 1")
    w("  set ell := La + (Eu + 1 + u1) / a - 1 with hell_def")
    w("  have hx : 0 < exp 1 + 1 + u := by linarith")
    w("  -- log(e+1+u) ≤ ℓ (monotonicity, then the tangent line at the anchor)")
    w("  have hlog : log (exp 1 + 1 + u) ≤ ell := by")
    w("    have hEu := Eu_ge")
    w("    have h1 : log (exp 1 + 1 + u) ≤ log (Eu + 1 + u1) := log_le_log hx (by linarith)")
    w("    have h2 := log_le_tangent (by linarith : 0 < Eu + 1 + u1) ha")
    w("    rw [hell_def]; linarith")
    w("  have hlog1 : 1 ≤ log (exp 1 + 1 + u) := by")
    w("    have h := log_le_log he0 (by linarith : exp 1 ≤ exp 1 + 1 + u)")
    w("    rwa [log_exp] at h")
    w("  -- b_B♮ bound")
    w("  have hk0 : (0 : ℝ) < kapU := by unfold kapU; norm_num")
    w("  have hlm : log (kapU * (exp 1 + 1 + u)) = log kapU + log (exp 1 + 1 + u) :=")
    w("    log_mul hk0.ne' hx.ne'")
    w("  have hl0 : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by")
    w("    apply log_nonneg; unfold kapU; nlinarith")
    w("  have hlk := LKu_ge")
    w("  have hN1 := N1u_ge")
    w("  have hin : 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π ≤ N1u * (LKu + ell) + N1u := by")
    w("    have a1 : 1 / π * log (kapU * (exp 1 + 1 + u)) ≤ N1u * (LKu + ell) :=")
    w("      mul_le_mul hN1 (by rw [hlm]; linarith) hl0 (by unfold N1u; norm_num)")
    w("    linarith")
    w("  have hin0 : 0 ≤ 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π := by positivity")
    w("  have hB : bBN u ≤ SP2u * (N1u * (LKu + ell) + N1u) := by")
    w("    unfold bBN; exact mul_le_mul SP2u_ge hin hin0 (by unfold SP2u; norm_num)")
    w("  have hB0 := bBN_nonneg hu")
    w("  -- 𝔡 bound")
    w("  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num")
    w("  have hD : dN n0Zeta u ≤ SP2u * n0Zeta * (ell - 1) := by")
    w("    rw [dN_eq n0Zeta hu]")
    w("    have e0 : 0 ≤ log (exp 1 + 1 + u) - 1 := by linarith")
    w("    have e1 : log (exp 1 + 1 + u) - 1 ≤ ell - 1 := by linarith")
    w("    have s1 : sqrt (π / 2) * n0Zeta ≤ SP2u * n0Zeta := mul_le_mul_of_nonneg_right SP2u_ge hn")
    w("    have s0 : 0 ≤ SP2u * n0Zeta := by unfold SP2u n0Zeta; norm_num")
    w("    calc sqrt (π / 2) * n0Zeta * (log (exp 1 + 1 + u) - 1)")
    w("        ≤ SP2u * n0Zeta * (log (exp 1 + 1 + u) - 1) := mul_le_mul_of_nonneg_right s1 e0")
    w("      _ ≤ SP2u * n0Zeta * (ell - 1) := mul_le_mul_of_nonneg_left e1 s0")
    w("  have hD0 := dN_nonneg hn hu")
    w("  have hA := bAzN_le")
    w("  have hA0 := bAzN_nonneg")
    w("  have hnum : (1 + u) * bBN u + (bAzN + dN n0Zeta u) ≤")
    w("      BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1) := by")
    w("    have : (1 + u) * bBN u ≤ (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) :=")
    w("      mul_le_mul (by linarith) hB hB0 (by linarith)")
    w("    linarith")
    w("  have hnum0 : 0 ≤ (1 + u) * bBN u + (bAzN + dN n0Zeta u) :=")
    w("    add_nonneg (mul_nonneg (by linarith) hB0) (add_nonneg hA0 hD0)")
    w("  -- weight bound")
    w("  have hw : w4 u ≤ 1 / r := by")
    w("    unfold w4")
    w("    apply one_div_le_one_div_of_le hr")
    w("    apply Real.le_sqrt_of_sq_le")
    w("    apply Real.le_sqrt_of_sq_le")
    w("    have : r ^ 4 = (r ^ 2) ^ 2 := by ring")
    w("    nlinarith")
    w("  have hw0 := (w4_pos u).le")
    w("  have hprod : w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) ≤")
    w("      (BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1)) / r := by")
    w("    rw [div_eq_mul_one_div, mul_comm _ (1 / r)]")
    w("    exact mul_le_mul hw hnum hnum0 (by positivity)")
    w("  have hsk := SKLu_ge")
    w("  have hP0 : 0 ≤ w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := mul_nonneg hw0 hnum0")
    w("  calc sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)))")
    w("      ≤ SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1)) / r) :=")
    w("        mul_le_mul hsk hprod hP0 (by unfold SKLu; norm_num)")
    w("    _ ≤ A0 := hfin")
    w("")
    write_cover_ok(w)
    w("/-! ## Anchors (Taylor-certified upper bounds of `log a`) -/")
    w("")
    for i, (a, La, n, m) in enumerate(anchors):
        w(f"theorem anchor{i} : log {lean_q(a)} ≤ {lean_q(La)} := by")
        w(f"  apply log_le_of_le_expLo (by norm_num) (by norm_num) {n} {m} (by norm_num)")
        w("  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]")
        w("  norm_num")
        w("")
    w("/-! ## Boxes -/")
    w("")
    w("/-- The ζ-branch function bounded by the boxes. -/")
    w("noncomputable def gZ (u : ℝ) : ℝ := sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)))")
    w("")
    for i, b in enumerate(boxes):
        a, La, n, m = anchors[b["anchor"]]
        w(f"theorem box{i} : ∀ u, {lean_q(b['u0'])} ≤ u → u ≤ {lean_q(b['u1'])} → gZ u ≤ A0 := by")
        w("  intro u h1 h2")
        w(f"  refine box_le (u0 := {lean_q(b['u0'])}) (u1 := {lean_q(b['u1'])}) (r := {lean_q(b['r'])})")
        w(f"    (a := {lean_q(a)}) (La := {lean_q(La)}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        w(f"    anchor{b['anchor']} ?_ u h1 h2")
        w("  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num")
        w("")
    write_cover_all(w, boxes)
    w("/-! ## N26♮: `a₀♮ ≤ A0` -/")
    w("")
    w("/-- Segment entry: `(κλ)^{1/2} φ₀♮(u)⁺ ≤ A0` for `0 ≤ u ≤ c̄`. -/")
    w("theorem a0_segment_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ cbarU) :")
    w("    sqrt (kapU * lamU) * max 0 (phi0 u) ≤ A0 := by")
    w("  have hc := cbar_le")
    w("  rw [phi0_eq h0]")
    w("  have hP0 : 0 ≤ w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := by")
    w("    have h0' := bAzN_nonneg; have h1' := bBN_nonneg h0; have h2' := (w4_pos u).le")
    w("    have h3' := dN_nonneg (show (0 : ℝ) ≤ n0Zeta by unfold n0Zeta; norm_num) h0")
    w("    exact mul_nonneg h2' (add_nonneg (mul_nonneg (by linarith) h1') (add_nonneg h0' h3'))")
    w("  rw [max_eq_right hP0]")
    w("  exact gZ_le h0 (h1.trans hc)")
    w("")
    w("/-- Curve entry: `(κλ)^{1/2} a₀^{♮,curve} ≤ A0` (`a₀^{♮,curve} = φ₀♮(c̄)` here, since `b_B♮(c̄) ≥ 0` and the")
    w("ζ branch dominates). -/")
    w("theorem a0_curve_le : sqrt (kapU * lamU) * curve0 ≤ A0 := by")
    w("  have hc0 : 0 ≤ cbarU := by unfold cbarU lamU; have := pi_pos; positivity")
    w("  have hB0 := bBN_nonneg hc0")
    w("  have hA0 := bAzN_nonneg")
    w("  have hd := dN_mono_n (show n0D1 ≤ n0Zeta by unfold n0D1 n0Zeta; norm_num) hc0")
    w("  have hm : (1 + cbarU) * max 0 (bBN cbarU) +")
    w("      max (bAzN + dN n0Zeta cbarU) (max 0 bAdN + dN n0D1 cbarU) =")
    w("      (1 + cbarU) * bBN cbarU + (bAzN + dN n0Zeta cbarU) := by")
    w("    rw [max_eq_right hB0]")
    w("    congr 1")
    w("    apply max_eq_left")
    w("    have h1 : max 0 bAdN ≤ bAzN := max_le hA0 bAdN_le_bAzN")
    w("    linarith")
    w("  unfold curve0")
    w("  rw [hm]")
    w("  exact gZ_le hc0 cbar_le")
    w("")
    w("end Goldbach.Cert.Box")
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")


# ------------------------------------------------------------------ 3. N10: (E*) monomlari, Lemma A7
def run_estar(K, n0D1a, n0za, a1, a0, Lstar_lo, slack, log):
    """Monomlar: (Q, a, [(b, form)]); form c degerleri -> c_lo = floor(c, 2) - slack. A7: sum_{b>0} b/(Llo+c_lo) <= a."""
    import C_4d as C4
    import C_lean_sensitivity as S
    import constants_4d_pre as c
    lam, kap, Ns = C4.A(S.LAM_FR), C4.A(S.KAP_FR), C4.A(S.NS_FR)
    kapm = kap - 1 / Ns.sqrt()
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0D1a, "n0z": n0za, "a1": a1, "a0": a0,
           "w": 1 / (lam * Ns.sqrt()) + C4.PI / kapm}
    fm = C4.Forms()
    Qs = C4.build_Q(par, K, fm)
    forms = {}
    for fid, (name, s, cc) in enumerate(fm.reg):
        clo_exact = c.exact_rat(cc.lower())
        forms[fid] = {"name": name, "c_lower_arb": F(int(clo_exact.p), int(clo_exact.q)),
                      "c_mid": float(c.exact_rat(cc.mid()))}
    out = []
    for qn, Q in Qs.items():
        for (e, fs), g in Q.t.items():
            assert g.lower() >= 0
            a = -F(e)
            terms = []
            for fid, b in fs:
                cl = forms[fid]["c_lower_arb"]
                clo = floor_r(cl, 2) - slack
                terms.append({"b": F(b), "form": forms[fid]["name"], "c_lo": clo, "c_mid": forms[fid]["c_mid"]})
            # A7 at Lstar_lo with c_lo
            pos_ok = all(Lstar_lo + t["c_lo"] > 0 for t in terms)
            s = sum((t["b"] / (Lstar_lo + t["c_lo"]) for t in terms if t["b"] > 0), F(0))
            out.append({"Q": qn, "a": a, "terms": terms, "pos_ok": pos_ok, "sum_pos": s, "ok": pos_ok and s <= a,
                        "margin": float(a - s)})
    return out, forms


def write_estar_lean(path, mons, Lstar_lo, slack):
    L = []
    w = L.append
    w("import Goldbach.Cert.BoxCore")
    w("")
    w("/-!")
    w("# Certificate N10: (E*)(ii) — monotonicity of the 46 monomials (Lemma A7) (Phase 5, step 2b)")
    w("")
    w("**Generated file** — produced by `code/numerics/cert_box_2b.py` (do not edit by hand).")
    w("")
    w("`code/notes/lemmas_4c_part3.md` §12 (expansion rule (X1)–(X6), Lemma A7′) and part 2 Lemma A7.")
    w("A monomial is `m(N) = γ N^{−a} ∏_j (log N + c_j)^{b_j}` (`γ ≥ 0`). `A7_antitone` proves:")
    w("if `L₀ + c_j > 0` for all j and `∑_{b_j>0} b_j/(L₀+c_j) ≤ a` (part 2 Lemma A7's condition, which")
    w("implies A7′'s, §12.2 part 2), then `m` is nonincreasing on `[e^{L₀}, ∞)`. The per-monomial")
    w("conditions are checked with **lower bounds** `c_j ≥ c_j^lo` (rational, rounded down to 2")
    w(f"decimals minus {lean_qb(slack)}) at `L₀ = {lean_qb(Lstar_lo)} ≤ L_* = log N_*`; any actual")
    w("`c_j ≥ c_j^lo` then satisfies the condition (`A7_of_lower`). The values `c_j^lo` are hypotheses")
    w("for the final composition (each `c_j` is a closed expression in the constants of §9.1).")
    w(f"Number of monomials: {len(mons)} (per quantity: see `code/numerics/cert_box_2b.py` output).")
    w("-/")
    w("")
    w("namespace Goldbach.Cert.Box")
    w("")
    w("open Real")
    w("")
    w("/-- `∑_j b_j log(L + c_j) − a L` (the logarithm of a monomial, up to `log γ`). -/")
    w("noncomputable def logMono (a : ℝ) (bc : List (ℝ × ℝ)) (L : ℝ) : ℝ :=")
    w("  (bc.map fun p => p.1 * log (L + p.2)).sum - a * L")
    w("")
    w("/-- The A7 sum `∑_j max(b_j,0)/(L₀ + c_j)`. -/")
    w("noncomputable def a7sum (bc : List (ℝ × ℝ)) (L0 : ℝ) : ℝ :=")
    w("  (bc.map fun p => max p.1 0 / (L0 + p.2)).sum")
    w("")
    w("theorem term_le {b c L0 L L' : ℝ} (hc : 0 < L0 + c) (h0 : L0 ≤ L) (h1 : L ≤ L') :")
    w("    b * log (L' + c) - b * log (L + c) ≤ (L' - L) * (max b 0 / (L0 + c)) := by")
    w("  have hx : 0 < L + c := by linarith")
    w("  have hx' : 0 < L' + c := by linarith")
    w("  have hlog : log (L' + c) - log (L + c) ≤ (L' - L) / (L + c) := by")
    w("    rw [← log_div hx'.ne' hx.ne']")
    w("    have := Real.log_le_sub_one_of_pos (div_pos hx' hx)")
    w("    have e : (L' + c) / (L + c) - 1 = (L' - L) / (L + c) := by field_simp; ring")
    w("    linarith")
    w("  have hlog0 : 0 ≤ log (L' + c) - log (L + c) := by")
    w("    have := log_le_log hx (by linarith : L + c ≤ L' + c); linarith")
    w("  have hfrac : (L' - L) / (L + c) ≤ (L' - L) / (L0 + c) :=")
    w("    div_le_div_of_nonneg_left (by linarith) hc (by linarith)")
    w("  rcases le_total b 0 with hb | hb")
    w("  · rw [max_eq_right hb]")
    w("    have : b * (log (L' + c) - log (L + c)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hlog0")
    w("    simp only [zero_div, mul_zero]; nlinarith")
    w("  · rw [max_eq_left hb]")
    w("    have h2 : b * (log (L' + c) - log (L + c)) ≤ b * ((L' - L) / (L0 + c)) :=")
    w("      mul_le_mul_of_nonneg_left (hlog.trans hfrac) hb")
    w("    have h3 : b * ((L' - L) / (L0 + c)) = (L' - L) * (b / (L0 + c)) := by ring")
    w("    nlinarith")
    w("")
    w("theorem sum_le (bc : List (ℝ × ℝ)) {L0 L L' : ℝ} (hc : ∀ p ∈ bc, 0 < L0 + p.2) (h0 : L0 ≤ L)")
    w("    (h1 : L ≤ L') : (bc.map fun p => p.1 * log (L' + p.2)).sum -")
    w("      (bc.map fun p => p.1 * log (L + p.2)).sum ≤ (L' - L) * a7sum bc L0 := by")
    w("  induction bc with")
    w("  | nil => simp [a7sum]")
    w("  | cons p l ih =>")
    w("    have hp := term_le (b := p.1) (hc p (by simp)) h0 h1")
    w("    have hl := ih (fun q hq => hc q (by simp [hq]))")
    w("    simp only [List.map_cons, List.sum_cons, a7sum] at hl ⊢")
    w("    nlinarith")
    w("")
    w("/-- **Lemma A7 (log form).** Under the A7 condition at `L₀`, `L ↦ logMono a bc L` is")
    w("nonincreasing on `[L₀, ∞)`. -/")
    w("theorem logMono_antitone {a : ℝ} (bc : List (ℝ × ℝ)) {L0 L L' : ℝ}")
    w("    (hc : ∀ p ∈ bc, 0 < L0 + p.2) (hA : a7sum bc L0 ≤ a) (h0 : L0 ≤ L) (h1 : L ≤ L') :")
    w("    logMono a bc L' ≤ logMono a bc L := by")
    w("  have := sum_le bc hc h0 h1")
    w("  unfold logMono")
    w("  have : (L' - L) * a7sum bc L0 ≤ (L' - L) * a := mul_le_mul_of_nonneg_left hA (by linarith)")
    w("  nlinarith")
    w("")
    w("/-- The monomial `γ N^{−a} ∏ (log N + c_j)^{b_j}` (real powers). -/")
    w("noncomputable def mono (γ a : ℝ) (bc : List (ℝ × ℝ)) (N : ℝ) : ℝ :=")
    w("  γ * N ^ (-a) * (bc.map fun p => (log N + p.2) ^ p.1).prod")
    w("")
    w("theorem prod_rpow_eq (bc : List (ℝ × ℝ)) {L : ℝ} (hc : ∀ p ∈ bc, 0 < L + p.2) :")
    w("    (bc.map fun p => (L + p.2) ^ p.1).prod = exp ((bc.map fun p => p.1 * log (L + p.2)).sum) := by")
    w("  induction bc with")
    w("  | nil => simp")
    w("  | cons p l ih =>")
    w("    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]")
    w("    rw [ih (fun q hq => hc q (by simp [hq])), Real.rpow_def_of_pos (hc p (by simp)), mul_comm (log _)]")
    w("")
    w("theorem mono_eq {γ a : ℝ} (bc : List (ℝ × ℝ)) {N : ℝ} (hN : 0 < N)")
    w("    (hc : ∀ p ∈ bc, 0 < log N + p.2) : mono γ a bc N = γ * exp (logMono a bc (log N)) := by")
    w("  unfold mono logMono")
    w("  rw [prod_rpow_eq bc hc, Real.rpow_def_of_pos hN, mul_assoc, ← Real.exp_add]")
    w("  congr 2; ring")
    w("")
    w("/-- **Lemma A7 (monomial form).** If `γ ≥ 0`, `L₀ + c_j > 0` and `∑_{b_j>0} b_j/(L₀+c_j) ≤ a`, then")
    w("`N ↦ γ N^{−a} ∏(log N + c_j)^{b_j}` is nonincreasing on `[e^{L₀}, ∞)`. -/")
    w("theorem A7_antitone {γ a : ℝ} (hγ : 0 ≤ γ) (bc : List (ℝ × ℝ)) {L0 : ℝ}")
    w("    (hc : ∀ p ∈ bc, 0 < L0 + p.2) (hA : a7sum bc L0 ≤ a) :")
    w("    AntitoneOn (mono γ a bc) (Set.Ici (exp L0)) := by")
    w("  intro N hN N' hN' hle")
    w("  simp only [Set.mem_Ici] at hN hN'")
    w("  have hN0 : 0 < N := lt_of_lt_of_le (exp_pos _) hN")
    w("  have hN0' : 0 < N' := lt_of_lt_of_le (exp_pos _) hN'")
    w("  have hL : L0 ≤ log N := by rw [← log_exp L0]; exact log_le_log (exp_pos _) hN")
    w("  have hLL : log N ≤ log N' := log_le_log hN0 hle")
    w("  have hcN : ∀ p ∈ bc, 0 < log N + p.2 := fun p hp => by have := hc p hp; linarith")
    w("  have hcN' : ∀ p ∈ bc, 0 < log N' + p.2 := fun p hp => by have := hc p hp; linarith")
    w("  rw [mono_eq bc hN0' hcN', mono_eq bc hN0 hcN]")
    w("  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (logMono_antitone bc hc hA hL hLL)) hγ")
    w("")
    w("theorem a7sum_le_of_lower (bcl : List (ℝ × ℝ × ℝ)) {L0 : ℝ}")
    w("    (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1) (hpos : ∀ p ∈ bcl, 0 < L0 + p.2.2) :")
    w("    a7sum (bcl.map fun p => (p.1, p.2.1)) L0 ≤ a7sum (bcl.map fun p => (p.1, p.2.2)) L0 := by")
    w("  induction bcl with")
    w("  | nil => simp [a7sum]")
    w("  | cons p l ih =>")
    w("    have h1 : max p.1 0 / (L0 + p.2.1) ≤ max p.1 0 / (L0 + p.2.2) := by")
    w("      apply div_le_div_of_nonneg_left (le_max_right _ _) (hpos p (by simp))")
    w("      have := hlo p (by simp); linarith")
    w("    have h2 := ih (fun q hq => hlo q (by simp [hq])) (fun q hq => hpos q (by simp [hq]))")
    w("    simp only [a7sum, List.map_cons, List.sum_cons] at h2 ⊢")
    w("    linarith")
    w("")
    w("/-- **A7 from lower bounds.** If the A7 condition holds for `(b_j, c_j^lo)` at `L₀` and")
    w("`c_j ≥ c_j^lo`, the monomial with the actual `c_j` is nonincreasing on `[e^{L₀}, ∞)`. -/")
    w("theorem A7_of_lower {γ a : ℝ} (hγ : 0 ≤ γ) (bcl : List (ℝ × ℝ × ℝ)) {L0 : ℝ}")
    w("    (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1) (hpos : ∀ p ∈ bcl, 0 < L0 + p.2.2)")
    w("    (hA : a7sum (bcl.map fun p => (p.1, p.2.2)) L0 ≤ a) :")
    w("    AntitoneOn (mono γ a (bcl.map fun p => (p.1, p.2.1))) (Set.Ici (exp L0)) := by")
    w("  apply A7_antitone hγ")
    w("  · intro q hq")
    w("    simp only [List.mem_map] at hq")
    w("    obtain ⟨p, hp, rfl⟩ := hq")
    w("    have := hpos p hp; have := hlo p hp; simp only; linarith")
    w("  · exact (a7sum_le_of_lower bcl hlo hpos).trans hA")
    w("")
    w(f"/-- `L₀ = {lean_qb(Lstar_lo)}`, a lower bound of `L_* = log N_*` (`Lstar_lo_le`). -/")
    w(f"noncomputable def LstarLo : ℝ := {lean_qb(Lstar_lo)}")
    w("")
    w("theorem Lstar_lo_le : LstarLo ≤ log 64670000000000 := by")
    w("  unfold LstarLo")
    w("  rw [show (30 : ℝ) = log (exp 30) from (log_exp 30).symm]")
    w("  apply log_le_log (exp_pos 30)")
    w("  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]")
    w("  have h := Real.exp_one_lt_d9")
    w("  calc exp 1 ^ 30 ≤ (2.7182818286 : ℝ) ^ 30 := pow_le_pow_left₀ (exp_pos 1).le h.le 30")
    w("    _ ≤ 64670000000000 := by norm_num")
    w("")
    w("/-! ## Monomial data `(b_j, c_j^lo)` and their A7 checks -/")
    w("")
    for i, mo in enumerate(mons):
        forms = ", ".join(t["form"] for t in mo["terms"])
        w(f"/-- Monomial {i} of `{mo['Q']}`: `a = {lean_qb(mo['a'])}`, forms [{forms}]. -/")
        lst = ", ".join(f"({lean_qb(t['b'])}, {lean_qb(t['c_lo'])})" for t in mo["terms"])
        w(f"noncomputable def monoData{i} : List (ℝ × ℝ) := [{lst}]")
        w(f"theorem mono{i}_pos : ∀ p ∈ monoData{i}, 0 < LstarLo + p.2 := by")
        if mo["terms"]:
            w(f"  intro p hp; simp only [monoData{i}, List.mem_cons, List.not_mem_nil, or_false] at hp")
            w(f"  rcases hp with " + " | ".join(["rfl"] * len(mo["terms"])) + " <;> norm_num [LstarLo]")
        else:
            w(f"  intro p hp; simp [monoData{i}] at hp")
        w(f"theorem mono{i}_A7 : a7sum monoData{i} LstarLo ≤ {lean_q(mo['a'])} := by")
        w(f"  simp only [a7sum, monoData{i}, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]")
        w("  norm_num")
        w("")
    w("/-- All A7 checks together. -/")
    parts = []
    for i, mo in enumerate(mons):
        parts.append(f"((∀ p ∈ monoData{i}, 0 < LstarLo + p.2) ∧ a7sum monoData{i} LstarLo ≤ {lean_q(mo['a'])})")
    w("theorem estar_all :")
    w("    " + (" ∧" + chr(10) + "    ").join(parts) + " :=")
    w("  ⟨" + ", ".join(f"⟨mono{i}_pos, mono{i}_A7⟩" for i in range(len(mons))) + "⟩")
    w("")
    w("end Goldbach.Cert.Box")
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")


LSTAR_N, LSTAR_M = None, None
PROFILE = os.environ.get('CERT_PROFILE') == '1'


# ------------------------------------------------------------------ 4. N22 / N23: kapali bicim ust sinirlar
def quad_bounds():
    """Quadrature.lean'deki kapali bicim ust sinirlar (ayni rasyonel kapsamalarla, kesin kesir):
    z0 <= sqrt(pi) sqrt(2) (2A + 4B/pi + 16C/pi^2),  A = 3.77417, B = 0.23767*10/27, C = 1/97
         <= 1.7725 * 1.41422 * (2A + 4B*0.31831 + 16C*0.31831^2)  <= Z0U = 77/4;
    J1(0)(c) <= (sqrt2/sqrt pi) (4 log2/pi + 4/pi^2 + 4c/pi)
         <= 1.41422*0.5642*(4*0.31831*0.6931471808 + 4*0.31831^2 + 4*0.31831 c) <= 1029/1000 + 1017/1000 c."""
    A, B, Cc = F(377417, 100000), F(23767, 270000), F(1, 97)
    I = F(318310, 10 ** 6)
    assert 1 / PI_LO <= I
    sp, s2, isp, l2 = F(17725, 10 ** 4), F(141422, 10 ** 5), F(5642, 10 ** 4), F(6931471808, 10 ** 10)
    assert sp * sp >= PI_HI and s2 * s2 >= 2 and F(177245, 100000) ** 2 <= PI_LO and isp * F(177245, 100000) >= 1
    z0_rat = sp * s2 * (2 * A + 4 * B * I + 16 * Cc * I * I)
    Z0U = F(77, 4)
    assert z0_rat <= Z0U
    K = s2 * isp
    JA_rat = K * (4 * I * l2 + 4 * I * I)
    JB_rat = K * 4 * I
    JA_u, JB_u = F(1029, 1000), F(1017, 1000)
    assert JA_rat <= JA_u and JB_rat <= JB_u
    # mpmath referans (ayni majorantin tam degeri; gercek integral degil)
    pi, e = mp.pi, mp.e
    z0_maj = mp.sqrt(2 * pi) * (2 * mpf(A) + 4 * mpf(B) / pi + 16 * mpf(Cc) / pi ** 2)
    Kj = mp.sqrt(2) / mp.sqrt(pi)
    return {"Z0U": Z0U, "JA_u": JA_u, "JB_u": JB_u, "z0_rational_chain": z0_rat, "JA_rational_chain": JA_rat,
            "JB_rational_chain": JB_rat, "z0_majorant_exact_mpmath": z0_maj,
            "JA_majorant_exact_mpmath": Kj * (4 * mp.log(2) / pi + 4 / pi ** 2),
            "JB_majorant_exact_mpmath": Kj * 4 / pi}


# ------------------------------------------------------------------ 5. C butcesi
def C_budget(n0D1, n0z, A0, Z0U, JA_u, JB_u, log):
    import C_4d as C4
    import C_lean_sensitivity as S
    import constants_4d_pre as c
    from flint import arb, fmpq
    K, info = S.build_K(10 ** 4, 10 ** 4, "lemma", 1000, log)
    lam, kap, Ns, b = C4.A(S.LAM_FR), C4.A(S.KAP_FR), C4.A(S.NS_FR), C4.A(S.B_FR)
    X0 = C4.A(S.X0_FR)
    kapm = kap - 1 / Ns.sqrt()
    nD = arb(fmpq(n0D1.numerator, n0D1.denominator))
    nZ = arb(fmpq(n0z.numerator, n0z.denominator))

    if params.P()["a0_formula"] == "natural":
        import C_4d_A6sharp as A6
        lemma = A6.lemma_U_sharp
    else:
        lemma = C4.lemma_U

    def evalC(Kx, a0_override=None, tol=arb(1e-9)):
        U = lemma(lam, kap, kapm, nD, nZ, tol=tol)
        a0 = U["a0"] if a0_override is None else a0_override
        par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": nD, "n0z": nZ, "a1": U["a1"], "a0": a0,
               "w": 1 / (lam * Ns.sqrt()) + C4.PI / kapm}
        sh = C4.sharp(par, Kx, Ns)
        m, _ = C4.mb(b, lam)
        eta = C4.eta_star(Ns, Kx["C2m"])
        Cv = C4.F1(b) * Kx["F2"] / ((1 - eta) ** 2) / m * sh["K"] + C4.X0_term(Ns, X0)
        return Cv, U, par
    # (i) referans: tumu kaba Euler/c_Lambda/kareleme, n0 ve a0 siki (tol 1e-9)
    C_ref, U_ref, _ = evalC(K)
    # (ii) bu adimin sertifikali degerleri: a0 -> A0, z0 -> Z0U, J10 -> JA + JB cL11
    Kc = dict(K)
    cL11 = K["cL11"]
    J10c = arb(fmpq(JA_u.numerator, JA_u.denominator)) + arb(fmpq(JB_u.numerator, JB_u.denominator)) * cL11
    Kc["z0"] = arb(fmpq(Z0U.numerator, Z0U.denominator))
    Kc["J10"] = J10c
    Kc["d0"] = Kc["f1"] + Kc["z0"] + 2 * Kc["J10"]
    Kc["R1"] = Kc["f1"] + Kc["z0"] + Kc["J10"]
    A0a = arb(fmpq(A0.numerator, A0.denominator))
    C_cert, U_c, par_c = evalC(Kc, a0_override=A0a)
    # yalniz a0
    C_a0only, _, _ = evalC(K, a0_override=A0a)
    # yalniz kareleme
    C_quadonly, _, _ = evalC(Kc)
    def up(x):
        q = c.exact_rat(x.upper())
        return F(int(q.p), int(q.q))
    res = {
        "settings": "P = M = 10^4 (lemma tail), quad n = 1000 (reference only), Lemma U tol 1e-9",
        "C_ref_tight_upper": str(up(C_ref)), "C_ref_tight_upper_decimal": float(up(C_ref)),
        "C_with_step2b_certified_upper": str(up(C_cert)), "C_with_step2b_certified_upper_decimal": float(up(C_cert)),
        "dC_step2b_total": float(up(C_cert) - up(C_ref)),
        "dC_a0_only": float(up(C_a0only) - up(C_ref)),
        "dC_quadrature_only": float(up(C_quadonly) - up(C_ref)),
        "a0_tight_upper": float(up(U_ref["a0"])), "a1_upper": float(up(U_ref["a1"])),
        "cL11_used": float(c.exact_rat(cL11.upper())), "J10_certified_at_cL11": float(up(J10c)),
        "z0_quad1000_upper": float(up(K["z0"])), "J10_quad1000_upper": float(up(K["J10"])),
    }
    CA = params.P()["CA"]
    if params.P()["version"] == "1.1":
        res["le_5.13"] = bool(C_cert.upper() <= arb(fmpq(513, 100)))
        res["le_coarse_5.126956813229"] = bool(C_cert.upper() <= arb(fmpq(5126956813229, 10 ** 12)))
        res["margin_to_5.13"] = float(F(513, 100) - up(C_cert))
    else:
        res["params_version"] = params.P()["version"]
        res["a0_formula"] = params.P()["a0_formula"]
        res["C_A"] = str(CA)
        res["le_C_A"] = bool(C_cert.upper() <= arb(fmpq(CA.numerator, CA.denominator)))
        res["margin_to_C_A"] = float(CA - up(C_cert))
    return res, (Kc, U_ref, par_c)


# ------------------------------------------------------------------ main
def main():
    global LSTAR_N, LSTAR_M
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--lean-dir", required=True)
    ap.add_argument("--a0", default=None, help="A0 (varsayilan: params.py surum degeri)")
    ap.add_argument("--params", default="1.3", help="parametre surumu (lean_certs/params.py)")
    ap.add_argument("--estar-slack", default="1/100")
    ap.add_argument("--progress", default=None)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    global KAP
    pv = params.use(args.params)
    KAP = pv["kap"]
    import C_lean_sensitivity as S
    S.KAP_FR = KAP
    os.makedirs(args.out, exist_ok=True)
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")
    T0 = time.time()

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    def prog(stage, done, total, status="calisiyor"):
        if not args.progress:
            return
        with open(args.progress, "w", encoding="utf-8") as f:
            f.write(f"deney: faz5_step2b (python sertifika ureticisi)\nasama: {stage}\nbiten/toplam: {done}/{total}\n"
                    f"baslangic: {datetime.fromtimestamp(T0):%Y-%m-%d %H:%M:%S}\n"
                    f"son guncelleme: {datetime.now():%Y-%m-%d %H:%M:%S}\nTAHMIN bitis: kisa (< 5 dk)\ndurum: {status}\n")

    log(f"cert_box_2b basladi {datetime.now().isoformat()} args={vars(args)}")
    M = {"experiment": "faz5_step2b_python", "seed": args.seed, "params_version": pv["version"],
         "kappa": str(KAP), "a0_formula": pv["a0_formula"]}
    prog("N07/N08", 0, 5)
    M["n0"] = check_n0()
    log(json.dumps(M["n0"], indent=1))
    prog("N26 kutular", 1, 5)
    A0 = F(args.a0) if args.a0 else pv["A0"]
    t = time.time()
    natural = pv["a0_formula"] == "natural"
    if natural:
        C = a0_constants_natural()
        boxes, anchors = a0_boxes_natural(C, A0, log)
        write_lemmaU_lean_natural(os.path.join(args.lean_dir, "BoxLemmaU.lean"), C, A0, boxes, anchors)
    else:
        C = a0_constants()
        boxes, anchors = a0_boxes(C, A0, log)
        write_lemmaU_lean(os.path.join(args.lean_dir, "BoxLemmaU.lean"), C, A0, boxes, anchors)
    log(f"a0: A0={A0} ({float(A0)}), kutu={len(boxes)}, capa={len(anchors)}, {time.time()-t:.1f}s")
    M["N26"] = {"A0": str(A0), "A0_decimal": float(A0), "n_boxes": len(boxes), "n_anchors": len(anchors),
                "cbar_upper": str(C["cbar_u"]), "constants": {k: str(v) for k, v in C.items()},
                "boxes": [{"u0": str(b["u0"]), "u1": str(b["u1"]), "r": str(b["r"]), "anchor": b["anchor"]} for b in boxes],
                "anchors": [{"a": str(a), "La": str(La), "n": n, "m": m} for a, La, n, m in anchors]}
    if natural:
        # tani (titiz DEGIL): sqrt(kappa lambda) phi0♮ maksimumu, mpmath izgara (10^4 nokta) + yerel arama
        skl = mp.sqrt(mpf(KAP) * mpf(LAM))
        cbf = mpf(C["cbar_u"])
        grid = [cbf * i / 10000 for i in range(10001)]
        vals = [skl * phi0_natural_mp(u) for u in grid]
        k = max(range(len(vals)), key=lambda i: vals[i])
        um = mp.findroot(lambda u: mp.diff(phi0_natural_mp, u), grid[k]) if 0 < k < len(grid) - 1 else grid[k]
        vmax = skl * phi0_natural_mp(um)
        M["N26"]["diag_sqrt_kl_phi0_natural_max_mpmath"] = mp.nstr(vmax, 15)
        M["N26"]["diag_argmax_u_mpmath"] = mp.nstr(um, 12)
        M["N26"]["diag_A0_minus_max"] = float(mpf(A0) - vmax)
        M["N26"]["diag_curve_entry_mpmath"] = mp.nstr(skl * phi0_natural_mp(mpf(C["cbar_u"])), 15)
        log(f"a0♮ tani: max sqrt(kl) phi0♮ ~ {mp.nstr(vmax, 15)} at u ~ {mp.nstr(um, 8)}; A0 - max = {float(mpf(A0) - vmax):.6g}")
    prog("N22/N23", 2, 5)
    qb = quad_bounds()
    Z0U, JA_u, JB_u = qb["Z0U"], qb["JA_u"], qb["JB_u"]
    M["N22_N23"] = {"Z0U": str(Z0U), "JA_u": str(JA_u), "JB_u": str(JB_u),
                    "z0_rational_chain": float(qb["z0_rational_chain"]),
                    "JA_rational_chain": float(qb["JA_rational_chain"]), "JB_rational_chain": float(qb["JB_rational_chain"]),
                    "z0_majorant_exact_mpmath": mp.nstr(qb["z0_majorant_exact_mpmath"], 15),
                    "JA_majorant_exact_mpmath": mp.nstr(qb["JA_majorant_exact_mpmath"], 15),
                    "JB_majorant_exact_mpmath": mp.nstr(qb["JB_majorant_exact_mpmath"], 15)}
    log(json.dumps(M["N22_N23"], indent=1))
    prog("C butcesi", 3, 5)
    res, (K, U_ref, par_c) = C_budget(N0D1, N0Z, A0, Z0U, JA_u, JB_u, log)
    M["C_budget"] = res
    log(json.dumps(res, indent=1))
    prog("N10 (E*)", 4, 5)
    from flint import arb, fmpq
    import constants_4d_pre as c
    # L_* alt siniri
    Lstar_lo = F(30)
    assert F(27182818286, 10 ** 10) ** 30 <= NSTAR  # e^30 <= N_* (Lean: Real.exp_one_lt_d9)
    log(f"L*_lo = {Lstar_lo} (e^30 <= N_*)")
    slack = F(args.estar_slack)
    nD = arb(fmpq(N0D1.numerator, N0D1.denominator))
    nZ = arb(fmpq(N0Z.numerator, N0Z.denominator))
    Kc = dict(K)  # K = constants with the step-2b certified z0, J10, d0, R1 (C_budget)
    mons, forms = run_estar(Kc, nD, nZ, par_c["a1"], arb(fmpq(A0.numerator, A0.denominator)), Lstar_lo, slack, log)
    nfail = sum(1 for m in mons if not m["ok"])
    perQ = {}
    for m in mons:
        perQ[m["Q"]] = perQ.get(m["Q"], 0) + 1
    log(f"(E*) monom: {len(mons)}, basarisiz: {nfail}, Q basina: {perQ}, min pay: {min(m['margin'] for m in mons):.4f}")
    assert nfail == 0
    write_estar_lean(os.path.join(args.lean_dir, "BoxEstar.lean"), mons, Lstar_lo, slack)
    M["N10"] = {"n_monomials": len(mons), "per_Q": perQ, "n_fail": nfail, "L_star_lo": str(Lstar_lo), "slack": str(slack),
                "min_margin_a_minus_sum": min(m["margin"] for m in mons),
                "forms_c_lo": {}, "monomials": [{"Q": m["Q"], "a": str(m["a"]),
                                                  "terms": [{"b": str(t["b"]), "form": t["form"], "c_lo": str(t["c_lo"]),
                                                             "c_mid": t["c_mid"]} for t in m["terms"]],
                                                  "margin": m["margin"]} for m in mons]}
    for m in mons:
        for t in m["terms"]:
            M["N10"]["forms_c_lo"][t["form"]] = {"c_lo": str(t["c_lo"]), "c_mid": t["c_mid"]}
    M["seconds"] = round(time.time() - T0, 1)
    json.dump(M, open(os.path.join(args.out, "cert_python.json"), "w", encoding="utf-8"), indent=1)
    prog("bitti", 5, 5, "bitti")
    log(f"bitti {time.time()-T0:.1f}s")


if __name__ == "__main__":
    main()
