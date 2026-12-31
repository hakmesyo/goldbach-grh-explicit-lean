"""A6 keskin surumu (A6-natural) ile C sabiti: Lemma U-natural (a_0) + 4d'nin AYNI aramasi ve secim kurali.

TEOREM SABITI DEGIL (<internal> karari bekliyor). On kayit: results/4d_C_A6sharp/<damga>/prereg.md.
Formul kaynagi: code/notes/lemmas_4c_part4.md §4 (Lemma U-natural); geri kalan her sey C_4d.py ile birebir.

C_4d.py DEGISTIRILMEZ: bu betik onu ice aktarir, yalniz `lemma_U` ve `progress` adlarini calisma aninda yeni
fonksiyonlara baglar ve C_4d.main()'i aynen cagirir (ayni izgara, asamalar, (E*) ve secim kodu). Sonra ek olcumler
(eski parametreler, Lean-uyumlu bilesik senaryolar, esik paylari) metrics.json'a eklenir.

Calistirma (proje kokunden):
    <data>/venv/Scripts/python.exe -B code/numerics/C_4d_A6sharp.py \
        --out results/4d_C_A6sharp/<damga> --progress results/_progress/4d_C_A6sharp.txt --seed 0
Duman testi:
    ... --smoke --out results/4d_C_A6sharp_smoke/<damga> --progress results/_progress/4d_C_A6sharp_smoke.txt
Deterministiktir; --seed yalniz kayit icindir.
"""
import argparse
import json
import math
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import C_4d as C4  # noqa: E402
import constants_4d_pre as c  # noqa: E402
from flint import arb  # noqa: E402

PI, E, ONE, ZERO = C4.PI, C4.E, C4.ONE, C4.ZERO
SQPI, S2P, SP2, N1 = C4.SQPI, C4.S2P, C4.SP2, C4.N1
iv2, up, flu, A = C4.iv2, C4.up, C4.flu, C4.A

ORIG_LEMMA_U = C4.lemma_U
EXP_NAME = "4d_C_A6sharp"
OLD_PAR = (Fr(207, 50), Fr(667, 1250), Fr(937, 2000), Fr(64670000000000))
C_4D_REF = "25610976263/5000000000"
THRESH = [("3.7", Fr(37, 10)), ("3.75", Fr(375, 100)), ("3.8", Fr(38, 10)), ("3.9", Fr(39, 10)), ("4.0", Fr(4)),
          ("4.5", Fr(45, 10)), ("5.1222", Fr(51222, 10000))]


# ------------------------------------------------------------ Lemma U-natural (lemmas_4c_part4.md §4)
def natural_parts(lam, kap, kapm, n0D1, n0z):
    cbar = 2 * PI * lam / (kapm * kapm)
    lk = kap.log()
    LEP = (E + 2 / PI).log()
    L2PE = (1 + 2 / (PI * E)).log()
    EP1 = E + 1
    bAn = SQPI * n0D1 * (1 + lk) + S2P * (N1 * (lk + LEP) + N1) + SP2 * n0D1 * L2PE
    bAzn = SQPI * n0z + S2P * (N1 * LEP + N1) + SP2 * n0z * L2PE

    def bBn(u):
        return SP2 * (N1 * (lk + (EP1 + u).log()) + N1)

    def dn(u, n):  # sqrt(pi/2) n log(1 + (1+u)/e) = sqrt(pi/2) n (log(e+1+u) - 1)
        return SP2 * n * ((EP1 + u).log() - 1)

    def w4(u):
        return (1 + u * u).sqrt().rsqrt()

    def phi0z(u):
        return ((1 + u) * bBn(u) + bAzn + dn(u, n0z)) * w4(u)

    def phi0d(u):
        return ((1 + u) * bBn(u) + bAn + dn(u, n0D1)) * w4(u)

    return {"cbar": cbar, "bAn": bAn, "bAzn": bAzn, "bBn": bBn, "dn": dn, "phi0z": phi0z, "phi0d": phi0d}


def argmax_float(f, cbar, npts=100000):
    """Yalniz tani: float izgarada yaklasik argmax (titiz DEGIL)."""
    cb = float(c.exact_rat(cbar.mid()))
    best = (-1e300, None)
    for i in range(npts + 1):
        u = cb * i / npts
        v = f(u)
        if v > best[0]:
            best = (v, u)
    return {"u_argmax_approx": best[1], "value_approx": best[0], "cbar_approx": cb, "grid_points": npts + 1,
            "at_endpoint": best[1] == cb, "note": "float izgara; yalniz tani, sinir DEGIL"}


def lemma_U_sharp(lam, kap, kapm, n0D1, n0z, tol=arb(1e-12), detail=False):
    r = ORIG_LEMMA_U(lam, kap, kapm, n0D1, n0z, tol=tol, detail=detail)  # a_1 (degismez) ve eski a_0 (karsilastirma)
    P = natural_parts(lam, kap, kapm, n0D1, n0z)
    cbar = P["cbar"]
    m0lo, m0ub = C4.sup_cf([P["phi0z"], P["phi0d"]], ZERO, cbar, tol, positive=True)
    max0 = arb.union(m0lo, m0ub)
    k1 = 1 / (1 + cbar * cbar).root(4)
    bBc = c.pos(P["bBn"](cbar))
    cz = k1 * ((1 + cbar) * bBc + P["bAzn"] + P["dn"](cbar, n0z))
    cd = k1 * ((1 + cbar) * bBc + c.pos(P["bAn"]) + P["dn"](cbar, n0D1))
    curve = c.amax(cz, cd)
    skl = (kap * lam).sqrt()
    a0n = skl * c.amax(max0, curve)
    out = dict(r)
    out.update({"a0": a0n, "a0_old": r["a0"], "max_phi0_plus": max0, "curve_entry": curve, "curve_zeta": cz,
                "curve_D1": cd, "bA": P["bAn"], "bAz": P["bAzn"], "bA_old": r["bA"], "bAz_old": r["bAz"],
                "max_phi0_plus_old": r["max_phi0_plus"], "curve_entry_old": r["curve_entry"]})
    if detail:
        zlo, zub = C4.sup_cf([P["phi0z"]], ZERO, cbar, tol, positive=True)
        dlo, dub = C4.sup_cf([P["phi0d"]], ZERO, cbar, tol, positive=True)
        out["phi0_branch_max"] = {"zeta": arb.union(zlo, zub), "D1": arb.union(dlo, dub)}
        out["beta_curve_entry"] = skl * curve
        out["beta_segment_entry"] = skl * max0
        # float tanilari: argmax yeri (eski ve yeni phi_0)
        lkf = math.log(float(c.exact_rat(kap.mid())))
        n1, sp2, s2p, sq = 1 / math.pi, math.sqrt(math.pi / 2), math.sqrt(2 / math.pi), math.sqrt(math.pi)
        nD, nz = float(c.exact_rat(n0D1.mid())), float(c.exact_rat(n0z.mid()))
        bAnf, bAznf = float(c.exact_rat(P["bAn"].mid())), float(c.exact_rat(P["bAzn"].mid()))
        bAof, bAzof = float(c.exact_rat(r["bA"].mid())), float(c.exact_rat(r["bAz"].mid()))
        e = math.e

        def new_f(u):
            bb = sp2 * (n1 * (lkf + math.log(e + 1 + u)) + n1)
            w = (1 + u * u) ** -0.25
            return w * ((1 + u) * bb + max(bAznf + sp2 * nz * (math.log(e + 1 + u) - 1),
                                             bAnf + sp2 * nD * (math.log(e + 1 + u) - 1)))

        def old_f(u):
            w = (1 + u * u) ** -0.25
            bz = sp2 * (n1 * (lkf + math.log(e + 1 + u)) + n1 + nz / e)
            bd = sp2 * (n1 * (lkf + math.log(e + 1 + u)) + n1 + nD / e)
            return w * max(bAzof + (1 + u) * bz, bAof + (1 + u) * bd)

        _ = (s2p, sq)
        out["argmax_phi0_new"] = argmax_float(new_f, cbar)
        out["argmax_phi0_old"] = argmax_float(old_f, cbar)
    return out


# ------------------------------------------------------------ ilerleme (C4.progress yerine; etiket farkli)
def progress(stage, done, total, status="calisiyor"):
    if C4.PROG is None:
        return
    now = time.time()
    frac = done / total if total else 1.0
    eta = ""
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(C4.T0 + (now - C4.T0) / max(frac, 1e-9)).strftime("%Y-%m-%d %H:%M:%S")
    with open(C4.PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: {EXP_NAME}\nasama: {stage}\nbiten/toplam: {done}/{total} ({100*frac:.1f}%)\n"
                f"baslangic: {datetime.fromtimestamp(C4.T0).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"TAHMIN bitis (bu asama, gozlenen hiza gore): {eta}\ndurum: {status}\n")


# ------------------------------------------------------------ sabit noktada C (C_lean_sensitivity.C_eval ile ayni zincir)
def C_at(par_fr, K, n0, tolU, lemma, estar=True):
    bf, lf, kf, Nf = par_fr
    lam, kap, Ns, b = A(lf), A(kf), A(Nf), A(bf)
    X0 = A(Fr(4 * 10 ** 18))
    kapm = kap - 1 / Ns.sqrt()
    U = lemma(lam, kap, kapm, n0["D1"], n0["z"], tol=arb(tolU))
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": U["a1"], "a0": U["a0"],
           "w": 1 / (lam * Ns.sqrt()) + PI / kapm}
    sh = C4.sharp(par, K, Ns)
    m, _ = C4.mb(b, lam)
    eta = C4.eta_star(Ns, K["C2m"])
    pref = C4.F1(b) * K["F2"] / ((1 - eta) ** 2) / m
    Cv = pref * sh["K"] + C4.X0_term(Ns, X0)
    out = {"C": Cv, "K": sh["K"], "a1": U["a1"], "a0": U["a0"], "s": sh["s"], "i": sh["i"], "j": sh["j"], "b": sh["b"]}
    if estar:
        cond, _, _ = C4.conditions_cheap(lam, kap, Ns, b, X0, K["C2m"])
        fm = C4.Forms()
        Qs = C4.build_Q(par, K, fm)
        es = C4.check_Estar(Qs, fm, Ns.log(), list(range(len(fm.reg))))
        cond = dict(cond)
        cond["C6"] = bool(es["all_ok"])
        out["cond"] = cond
    return out


def thresholds(Cv, ok):
    res = {}
    for name, v in THRESH:
        res[name] = {"C_le": (bool(Cv.upper() <= A(v)) if ok else "gecerli degil"),
                     "margin_e_minus_C_upper": float(c.exact_rat((A(v) - up(Cv)).mid()))}
    return res


def rec(ev, n0r=None):
    if n0r is not None:
        r = n0r["r"]
        ev["cond"]["C5"] = bool(r["n0D1"].upper() <= arb(r["n0D1_rat"]) and r["n0z"].upper() <= arb(r["n0z_rat"]))
    ok = all(ev["cond"].values())
    return {"C_interval": iv2(ev["C"]), "C_rational_upper": str(c.dec_up(ev["C"], 12)), "C_upper_decimal": flu(ev["C"]),
            "a1": iv2(ev["a1"]), "a0": iv2(ev["a0"]), "K_plus_star": iv2(ev["K"]),
            "s_sharp": iv2(ev["s"]), "i_sharp": iv2(ev["i"]), "j_sharp": iv2(ev["j"]), "b_sharp": iv2(ev["b"]),
            "conditions_C1_C7": ev["cond"], "all_conditions_ok": ok, "thresholds": thresholds(ev["C"], ok)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default="results/_progress/4d_C_A6sharp.txt")
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--seed", type=int, default=0, help="kullanilmiyor (deterministik)")
    args = ap.parse_args()
    t_start = time.time()
    # ---- 1) 4d aramasi ve secimi, a_0 -> a_0-natural
    C4.lemma_U = lemma_U_sharp
    C4.progress = progress
    argv = [sys.argv[0], "--out", args.out, "--progress", args.progress, "--seed", str(args.seed)]
    if args.smoke:
        argv.append("--smoke")
    sys.argv = argv
    C4.main()
    mpath = os.path.join(args.out, "metrics.json")
    M = json.load(open(mpath, encoding="utf-8"))
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    log(f"[{EXP_NAME}] C_4d.main bitti ({time.time()-t_start:.1f}s); ek olcumler basliyor")
    M["meta"]["experiment"] = EXP_NAME
    M["meta"]["status_label"] = "A6 keskin surum; teorem sabiti DEGIL - kullanici karari bekliyor"
    M["meta"]["formula_a0"] = "code/notes/lemmas_4c_part4.md §4 Lemma U-natural (a_0-natural); a_1 Lemma U (Rev. 1) degismez"
    M["meta"]["implementation"] = "C_4d.py degistirilmeden; C_4d.lemma_U -> lemma_U_sharp, C_4d.main() aynen"
    sel = M.get("result", {}).get("selected_parameters")
    if sel is None:
        M["A6sharp_extra"] = {"status": "basarisiz: secim yok; ek olcumler yapilmadi"}
        json.dump(M, open(mpath, "w", encoding="utf-8"), indent=2, ensure_ascii=False)
        progress("bitti", 1, 1, status="basarisiz: secim yok")
        return
    newpar = (Fr(sel["b"]), Fr(sel["lambda"]), Fr(sel["kappa"]), Fr(sel["N_star"]))
    # eski a_0 (ayni secilen noktada) ve argmax tanisi, lemma_U blogu
    lam, kap, Ns = A(newpar[1]), A(newpar[2]), A(newpar[3])
    kapm = kap - 1 / Ns.sqrt()
    n0 = {"D1": A(Fr(M["n0"]["n0_D1_used"])),
          "z": A(Fr(M["n0"]["n0_zeta_used"]))}
    U = lemma_U_sharp(lam, kap, kapm, n0["D1"], n0["z"], detail=True)
    M["lemma_U"]["A6sharp"] = {
        "a0_natural": iv2(U["a0"]), "a0_old_same_point": iv2(U["a0_old"]),
        "a0_natural_le_a0_old": bool(U["a0"].upper() <= U["a0_old"].upper()),
        "a0_reduction": iv2(U["a0_old"] - U["a0"]),
        "b_A_natural": iv2(U["bA"]), "b_A_zeta_natural": iv2(U["bAz"]), "b_A_old": iv2(U["bA_old"]),
        "b_A_zeta_old": iv2(U["bAz_old"]),
        "max_phi0_natural_plus": iv2(U["max_phi0_plus"]), "max_phi0_old_plus": iv2(U["max_phi0_plus_old"]),
        "curve_entry_natural": iv2(U["curve_entry"]), "curve_entry_old": iv2(U["curve_entry_old"]),
        "curve_zeta_natural": iv2(U["curve_zeta"]), "curve_D1_natural": iv2(U["curve_D1"]),
        "a0_active_entry_natural": "segment max phi0^+" if U["max_phi0_plus"] > U["curve_entry"] else (
            "curve" if U["curve_entry"] > U["max_phi0_plus"] else "belirsiz (ortusuyor)"),
        "phi0_branch_max_natural": {k: iv2(v) for k, v in U["phi0_branch_max"].items()},
        "argmax_phi0_natural": U["argmax_phi0_new"], "argmax_phi0_old": U["argmax_phi0_old"],
        "source": "lemmas_4c_part4.md §4"}
    json.dump(M, open(mpath, "w", encoding="utf-8"), indent=2, ensure_ascii=False)

    # ---- 2) ek olcumler: tam hassasiyet K (eski noktada), bilesik senaryolar
    import C_lean_sensitivity as CL  # noqa: E402  (ice aktarma sayaclari ekler; algoritma ayni)
    CL.PROG = None
    if args.smoke:
        full = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)
        comps = [("composite_coarse_lemma", dict(full))]
    else:
        full = dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12)
        coarse = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)
        mid = dict(P=10 ** 5, M=10 ** 5, route="lemma", n=5000, tol0=1e-4, tolU=1e-4)
        comps = [("composite_coarse_lemma", coarse), ("composite_coarse_cheb", dict(coarse, route="cheb")),
                 ("composite_mid_lemma", mid), ("composite_mid_cheb", dict(mid, route="cheb"))]
    steps = [("full", full)] + comps
    X = {"params_new_selected": {"b": str(newpar[0]), "lambda": str(newpar[1]), "kappa": str(newpar[2]),
                                 "N_star": str(newpar[3])},
         "params_old_4d": {"b": "207/50", "lambda": "667/1250", "kappa": "937/2000", "N_star": "64670000000000"},
         "thresholds_rule": "C_ust <= e (arb ust ucu, kesin); yalniz (C1)-(C7) tutuyorsa gecerli; pay = e - C_ust",
         "scenarios": {}}
    for i, (name, cfg) in enumerate(steps):
        progress(f"ek olcum {name}", i, len(steps))
        t = time.time()
        K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
        n0r = CL.n0_tol(cfg["tol0"], log)
        S = {"settings": cfg, "n0_D1": str(n0r["r"]["n0D1_rat"]), "n0_zeta": str(n0r["r"]["n0z_rat"]),
             "C2m_rational": info["C2m_rational"]}
        for pname, pfr in (("new_selected", newpar), ("old_4d", OLD_PAR)):
            evn = C_at(pfr, K, n0r["n0"], cfg["tolU"], lemma_U_sharp)
            S[f"A6sharp@{pname}"] = rec(evn, n0r)
            if pname == "old_4d" or name == "full":
                evo = C_at(pfr, K, n0r["n0"], cfg["tolU"], ORIG_LEMMA_U)
                S[f"A6old@{pname}"] = rec(evo, n0r)
            log(f"[{name}] {pname}: C_A6sharp in {evn['C']} cond {evn['cond']}")
        if name == "full" and not args.smoke:
            S["A6old@old_4d_matches_4d_C"] = S["A6old@old_4d"]["C_rational_upper"] == C_4D_REF
            S["ref_4d_C"] = C_4D_REF
            S["A6sharp@new_selected_matches_main_selection"] = (
                S["A6sharp@new_selected"]["C_rational_upper"] == M["result"]["C_rational_upper"])
        S["seconds"] = round(time.time() - t, 1)
        X["scenarios"][name] = S
    X["selected_thresholds"] = thresholds(C4.A(Fr(M["result"]["C_rational_upper"])) + 0 * ONE,
                                          bool(M["result"].get("all_conditions_ok")))
    M["A6sharp_extra"] = X
    json.dump(M, open(mpath, "w", encoding="utf-8"), indent=2, ensure_ascii=False)
    ok = args.smoke or X["scenarios"]["full"].get("A6old@old_4d_matches_4d_C", False)
    status = "bitti" if ok else "basarisiz: eski a0 ile 4d degeri yeniden uretilmedi"
    progress("bitti", 1, 1, status=status)
    log(f"[{EXP_NAME}] bitti {datetime.now().isoformat()} toplam {time.time()-t_start:.1f}s; durum: {status}")


if __name__ == "__main__":
    main()
