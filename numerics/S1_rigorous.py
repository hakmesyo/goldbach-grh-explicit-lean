"""S1 (i+) iyilestirmesi: titiz (arb, yukari yuvarlamali) a_0' ve C_new ust sinirlari.

On kayit: state/definitions.md Surum 1.5; lemma ve sabitler: code/notes/S1_iplus_lemma.md (hesaptan ONCE yazildi;
varyant secimi (i+), t_1 = 1/100000).

Uygulama: code/numerics/C_4d_A6sharp.py icindeki C_at zinciri (C_4d.py, C_lean_sensitivity.py, constants_4d_pre.py)
DEGISTIRILMEDEN cagrilir; yalniz Lemma 7.4'un a_0'i (i+) surumuyle (notun §3.4-3.6) degistirilir. a_1 ayni fonksiyondan
(C_4d.lemma_U) gelir ve degismez.

Senaryolar (results/4d_C_A6sharp/20261127-153308 ile ayni ayarlar):
  full                   : P = M = 10^8, route lemma, n = 200000, tol0 = 1e-6, tolU = 1e-12  (tam hassasiyet)
  composite_coarse_lemma : P = M = 10^4, route lemma, n = 1000,   tol0 = 1e-3, tolU = 1e-3   (Lean-uyumlu "tumu kaba")
Her senaryoda iki a_0: "base" (C_4d_A6sharp.lemma_U_sharp; regresyon) ve "iplus".
Regresyon olcutu: base C ust ucu (12 ondalik yukari) full'da 2174143521563/500000000000, kabada
870261034683/200000000000 olmali; tutmazsa kosu "basarisiz".

Parametreler sabit (Surum 1.5 madde 2): b = 207/50, lambda = 667/1250, kappa = 3773/10000, N_* = 64670000000000,
X_0 = 4*10^18, k = 3.

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/numerics/S1_rigorous.py --out results/S1_rigorous/<damga> --seed 0
Duman testi (yalniz kaba senaryo):
  ... --smoke --out results/S1_rigorous_smoke/<damga> --progress results/_progress/S1_rigorous_smoke.txt
Deterministik; --seed yalniz kayit icindir.
"""
import argparse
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
ROOT = os.path.abspath(os.path.join(NUM, "..", ".."))
sys.path.insert(0, NUM)
import C_4d_A6sharp as CA6  # noqa: E402
import C_4d as C4  # noqa: E402
import constants_4d_pre as c  # noqa: E402
import C_lean_sensitivity as CL  # noqa: E402
import flint  # noqa: E402
from flint import arb, fmpq  # noqa: E402

PI, E, ONE, ZERO = C4.PI, C4.E, C4.ONE, C4.ZERO
SQPI, S2P, SP2, N1 = C4.SQPI, C4.S2P, C4.SP2, C4.N1
iv2, flu, A = C4.iv2, C4.flu, C4.A

PAR = (Fr(207, 50), Fr(667, 1250), Fr(3773, 10000), Fr(64670000000000))  # b, lambda, kappa, N_*
T1 = fmpq(1, 100000)  # notun §5'i: hesaptan once sabitlendi
REG = {"full": "2174143521563/500000000000", "composite_coarse_lemma": "870261034683/200000000000"}
NOTE = os.path.join(ROOT, "code", "notes", "S1_iplus_lemma.md")
CAND = [("3.11", Fr(311, 100)), ("3.12", Fr(312, 100)), ("3.13", Fr(313, 100)), ("3.15", Fr(315, 100)),
        ("3.2", Fr(32, 10)), ("3.25", Fr(325, 100)), ("3.3", Fr(33, 10)), ("3.5", Fr(35, 10)), ("4.4", Fr(44, 10))]

ap = argparse.ArgumentParser()
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--progress", default=os.path.join(ROOT, "results", "_progress", "S1_rigorous.txt"))
args = ap.parse_args()
OUT = os.path.abspath(args.out)
os.makedirs(OUT, exist_ok=True)
LOGF = open(os.path.join(OUT, "log.txt"), "a", encoding="utf-8")
T0 = time.time()
START = datetime.now()


def log(m):
    s = f"[{time.time() - T0:8.2f}s] {m}"
    print(s, flush=True)
    LOGF.write(s + "\n")
    LOGF.flush()


def progress(stage, done, total, status="calisiyor"):
    now = datetime.now()
    frac = done / total if total else 1.0
    eta = "-"
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(START.timestamp() + (now - START).total_seconds() / frac).strftime(
            "%Y-%m-%d %H:%M:%S")
    os.makedirs(os.path.dirname(args.progress), exist_ok=True)
    with open(args.progress, "w", encoding="utf-8") as f:
        f.write(f"deney: S1_rigorous{' (smoke)' if args.smoke else ''}\nkosu klasoru: {OUT}\nasama: {stage}\n"
                f"biten/toplam: {done}/{total} ({100 * frac:.1f}%)\nbaslangic: {START:%Y-%m-%d %H:%M:%S}\n"
                f"son guncelleme: {now:%Y-%m-%d %H:%M:%S}\nTAHMIN bitis (gozlenen hiza gore): {eta}\n"
                f"durum: {status}\n")


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


# ------------------------------------------------------------------ (i+) Lemma 7.4 (notun §3.4-3.6)
def make_lemma_iplus(Ns):
    Lh = Ns.log() / 2  # L_*/2

    def lemma_U_iplus(lam, kap, kapm, n0D1, n0z, tol=arb(1e-12), detail=False):
        r = CA6.ORIG_LEMMA_U(lam, kap, kapm, n0D1, n0z, tol=tol, detail=False)  # a_1 (degismez)
        P = CA6.natural_parts(lam, kap, kapm, n0D1, n0z)
        cbar, bAn, bAzn, bBn, dn = P["cbar"], P["bAn"], P["bAzn"], P["bBn"], P["dn"]
        EP1 = E + 1
        cA = SQPI * n0D1 + S2P * N1
        cB = SP2 * N1
        cstar = Lh * cA

        def w4(u):
            return (1 + u * u).sqrt().rsqrt()

        def Uz(u):  # U_zeta(u) = b_A^zeta + sqrt(pi/2)(1+u)(n1 log(e+1+u) + n1) + d_{n0z}(u)
            return bAzn + SP2 * (1 + u) * (N1 * (EP1 + u).log() + N1) + dn(u, n0z)

        def phi0x(u):  # zeta dali, segment: w(u) (U_zeta(u) - (L_*/2) phi~(u))
            return (Uz(u) - Lh * (cA + cB * (1 + u))) * w4(u)

        phi0d = P["phi0d"]  # w(u)(b_A + (1+u) b_B(u) + d_{n0D1}(u)), degismez
        m0lo, m0ub = C4.sup_cf([phi0x, phi0d], ZERO, cbar, tol, positive=True)
        seg = arb.union(m0lo, m0ub)
        # egri
        t1 = arb(T1)

        def kf(t):
            return t / (t * t + cbar * cbar).root(4)

        def hf(t):
            return (t + cbar) / (t * t + cbar * cbar).root(4)

        def bB_curve(t):  # b_B(t, cbar/t) = sqrt(pi/2)(n1 log(kappa((e+1)t + cbar)) + n1)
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
               "beta_t1": beta, "c_star": cstar, "bAz": bAzn, "bA": bAn, "cbar": cbar, "skl": skl}
        if detail:
            zl, zu = C4.sup_cf([phi0x], ZERO, cbar, tol, positive=False)
            dl, du = C4.sup_cf([phi0d], ZERO, cbar, tol, positive=False)
            out["segment_branch_max"] = {"zeta_iplus": arb.union(zl, zu), "D1": arb.union(dl, du)}
            out["a0_segment_entry"] = skl * seg
            out["a0_curve_entry"] = skl * curve
            out["a0_curve_parts"] = {"E_lo": skl * E_lo, "E_hi": skl * E_hi, "c_d": skl * cd}
            if seg > curve:
                act = "segment"
            elif curve > seg:
                act = "curve"
            else:
                act = "belirsiz (ortusuyor)"
            out["active_entry"] = act
            if act == "segment":
                out["segment_active_branch"] = ("D1" if out["segment_branch_max"]["D1"] >
                                                out["segment_branch_max"]["zeta_iplus"] else
                                                ("zeta" if out["segment_branch_max"]["zeta_iplus"] >
                                                 out["segment_branch_max"]["D1"] else "belirsiz"))
        return out

    return lemma_U_iplus


def thresholds(Cv, ok):
    res = {}
    for name, v in CAND:
        res[name] = {"C_le": (bool(Cv.upper() <= A(v)) if ok else "gecerli degil"),
                     "margin_e_minus_C_upper": float(c.exact_rat((A(v) - C4.up(Cv)).mid()))}
    return res


def main():
    with open(os.path.join(OUT, "command.txt"), "w", encoding="utf-8") as f:
        f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
    with open(os.path.join(OUT, "seeds.txt"), "w", encoding="utf-8") as f:
        f.write(f"seed={args.seed} (deterministik; rastgele sayi kullanilmaz)\n")
    files = [HERE] + [os.path.join(NUM, f) for f in ("C_4d_A6sharp.py", "C_4d.py", "C_lean_sensitivity.py",
                                                      "constants_4d_pre.py")] + [NOTE,
                                                                                 os.path.join(ROOT, "state",
                                                                                              "definitions.md")]
    with open(os.path.join(OUT, "env.txt"), "w", encoding="utf-8") as f:
        f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
                f"python-flint {flint.__version__}\narb hassasiyet (bit) {flint.ctx.prec}\n")
        for p in files:
            f.write(f"sha256 {p} {sha(p)}\n")
    log(f"S1_rigorous basladi; smoke={args.smoke}; t1 = {T1}; prec = {flint.ctx.prec}")
    lam, kap, Ns = A(PAR[1]), A(PAR[2]), A(PAR[3])
    kapm = kap - 1 / Ns.sqrt()
    lemma_iplus = make_lemma_iplus(Ns)
    CL.PROG = None
    full = dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12)
    coarse = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)
    steps = [("composite_coarse_lemma", coarse)] if args.smoke else [("full", full), ("composite_coarse_lemma", coarse)]
    M = {"label": "S1 (i+) titiz hesap (arb, yukari yuvarlamali); teorem sabiti KULLANICI tarafindan secilir",
         "variant": "iplus", "note": "code/notes/S1_iplus_lemma.md", "t1": str(T1),
         "parameters": {"b": "207/50", "lambda": "667/1250", "kappa": "3773/10000", "N_star": "64670000000000",
                        "X0": "4e18", "k": 3, "reoptimised": False},
         "regression_reference": {"source": "results/4d_C_A6sharp/20261127-153308/metrics.json "
                                            "(A6sharp_extra.scenarios.<s>.A6sharp@new_selected.C_rational_upper)",
                                  **REG},
         "scenarios": {}}
    nst = len(steps) * 3
    done = 0
    ok_all = True
    for name, cfg in steps:
        progress(f"{name}: sabitler (K, n0)", done, nst)
        t = time.time()
        K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
        n0r = CL.n0_tol(cfg["tol0"], log)
        done += 1
        S = {"settings": cfg, "n0_D1": str(n0r["r"]["n0D1_rat"]), "n0_zeta": str(n0r["r"]["n0z_rat"]),
             "C2m_rational": info["C2m_rational"]}
        progress(f"{name}: base (regresyon)", done, nst)
        evb = CA6.C_at(PAR, K, n0r["n0"], cfg["tolU"], CA6.lemma_U_sharp)
        rb = CA6.rec(evb, n0r)
        S["base"] = {k: rb[k] for k in ("C_interval", "C_rational_upper", "C_upper_decimal", "a1", "a0",
                                        "conditions_C1_C7", "all_conditions_ok")}
        if name in REG:
            S["base"]["regression_ok"] = rb["C_rational_upper"] == REG[name]
            ok_all = ok_all and S["base"]["regression_ok"]
        log(f"[{name}] base: C in {evb['C']} -> {rb['C_rational_upper']} (regresyon {S['base'].get('regression_ok')}); "
            f"a0 {evb['a0']}")
        done += 1
        progress(f"{name}: iplus", done, nst)
        evi = CA6.C_at(PAR, K, n0r["n0"], cfg["tolU"], lemma_iplus)
        ri = CA6.rec(evi, n0r)
        Ud = lemma_iplus(lam, kap, kapm, n0r["n0"]["D1"], n0r["n0"]["z"], tol=arb(cfg["tolU"]), detail=True)
        S["iplus"] = {k: ri[k] for k in ("C_interval", "C_rational_upper", "C_upper_decimal", "a1", "a0",
                                         "K_plus_star", "s_sharp", "i_sharp", "j_sharp", "b_sharp",
                                         "conditions_C1_C7", "all_conditions_ok")}
        S["iplus"]["a1_equal_to_base"] = (ri["a1"] == rb["a1"])
        S["iplus"]["a0_le_base_a0"] = bool(evi["a0"].upper() <= evb["a0"].upper())
        S["iplus"]["C_le_base_C"] = bool(evi["C"].upper() <= evb["C"].upper())
        S["iplus"]["C_rel_change_vs_base_upper_pct"] = float(
            c.exact_rat(((C4.up(evi["C"]) - C4.up(evb["C"])) / C4.up(evb["C"]) * 100).mid()))
        S["iplus"]["lemma_detail"] = {
            "a0_segment_entry": iv2(Ud["a0_segment_entry"]), "a0_curve_entry": iv2(Ud["a0_curve_entry"]),
            "a0_curve_parts": {k: iv2(v) for k, v in Ud["a0_curve_parts"].items()},
            "active_entry": Ud["active_entry"], "segment_active_branch": Ud.get("segment_active_branch"),
            "segment_branch_max_unscaled": {k: iv2(v) for k, v in Ud["segment_branch_max"].items()},
            "beta_t1": iv2(Ud["beta_t1"]), "beta_t1_le_0": bool(Ud["beta_t1"] <= 0),
            "c_star": iv2(Ud["c_star"]), "b_A_zeta": iv2(Ud["bAz"]), "b_A": iv2(Ud["bA"]),
            "bAz_minus_cstar_lt_0": bool(Ud["bAz"] - Ud["c_star"] < 0), "cbar": iv2(Ud["cbar"]),
            "a0_from_detail_equals_chain": bool(Ud["a0"].upper() == evi["a0"].upper())}
        S["iplus"]["thresholds_info"] = thresholds(evi["C"], ri["all_conditions_ok"])
        log(f"[{name}] iplus: a0 in {evi['a0']} (seg {Ud['a0_segment_entry']}, egri {Ud['a0_curve_entry']}, aktif "
            f"{Ud['active_entry']}/{Ud.get('segment_active_branch')}); C in {evi['C']} -> {ri['C_rational_upper']}; "
            f"kosullar {ri['conditions_C1_C7']}; beta(t1) {Ud['beta_t1']}")
        S["seconds"] = round(time.time() - t, 1)
        M["scenarios"][name] = S
        done += 1
    M["regression_all_ok"] = ok_all if not args.smoke else "smoke (yalniz kaba)"
    M["seconds"] = round(time.time() - T0, 1)
    with open(os.path.join(OUT, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M, f, indent=1, ensure_ascii=False, default=str)
    status = "bitti" if ok_all else "basarisiz: regresyon (base C) tutmadi"
    progress("bitti", nst, nst, status=status)
    log(f"bitti; durum {status}; {OUT}")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        progress("hata", 0, 1, status=f"basarisiz: {type(e).__name__}: {e}")
        log(f"BASARISIZ: {type(e).__name__}: {e}")
        raise
