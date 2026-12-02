"""A3 oranları ve S5 ek denetimi, (i+) zincirinde ve eski (Sürüm 1.3, C = 4.4) zincirde. TANI; teorem sabiti DEĞİL.

Kaynak zincir: code/numerics/S1_rigorous.py (asıl koşu results/S1_rigorous/20261130-165231). Bu betik
S1_rigorous.py'yi DEĞİŞTİRMEZ ve içe aktarmaz (o dosya içe aktarılınca argparse çalıştırır); `make_lemma_iplus`
fonksiyonunun kaynağı S1_rigorous.py'den ast ile AYNEN alınır ve aynı globallerle derlenir (kod sha'sı env.txt'te).
C zinciri CA6.C_at'in gövdesiyle aynıdır (C4.sharp, C4.mb, C4.eta_star, C4.F1, C4.X0_term); ek olarak ön çarpan ve
sharp terimleri döndürülür. Ayarlar: S1_rigorous "full" senaryosu (P = M = 10^8, lemma, n = 200000, tol0 = 1e-6,
tolU = 1e-12), parametreler Tablo 1 (b = 207/50, λ = 667/1250, κ = 3773/10000, N_* = 6.467·10^13).

Ölçülenler (her iki a_0 için: "base" = C_4d_A6sharp.lemma_U_sharp, "iplus" = make_lemma_iplus):
  C_lead = F1 F2 F3 (1-η_*)^-2 · λ a1²/4 (s3 eq:Clead; paper_numbers_v4 ile aynı formül), C_lead/C, C/C_lead,
  N_*-terimi payı, alt-mertebe payı = ön çarpan·(K⁺_* − λa1²/4)/C ve 1 − C_lead/C;
  𝔰♯, 𝔦♯, 𝔧♯, 𝔟♯ terimleri (C4.sharp s_terms, i_terms, eps_I_parts, j_terms, b_terms);
  tek-terim-silme payları (C_4d.py 4d-15 kuralı: pay_K = 1 − K(terim silinmiş)/K⁺_*, pay_C = 1 − (ön·K_x + N_*-t.)/C);
  ζ tanısı (4d-15 kuralı): n0^ζ → n0^{D1} hem Lemma 7.4'te hem sharp'ta; pay_C = 1 − (ön·K_ζ + N_*-t.)/C.
S5: √(κλ)·curve_D1 (lemma_U_sharp) ile a0' (iplus) aralıkları ve 12 ondalık yukarı yuvarlanmış üst uçları.
Regresyon (eski zincir): C_lead ≈ 1.7626, pay %40.5, kat 2.47, ζ tanısı %28 (makaledeki değerler) + C üst ucu
2174143521563/500000000000; (i+) C üst ucu 1553202849607/500000000000 (S1_rigorous ile aynı olmalı).

Çalıştırma (proje kökünden):
  <data>/venv/Scripts/python.exe -B code/numerics/S1_ratios.py --out results/S1_ratios/<damga> --seed 0
Duman testi (kaba ayar P = M = 10^4, n = 1000, tol 1e-3; regresyon değerleri bu ayarda beklenmez):
  ... --smoke --out results/S1_ratios_smoke/<damga>
Deterministik; --seed yalnız kayıt içindir.
"""
import argparse
import ast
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

S1R = os.path.join(NUM, "S1_rigorous.py")
S1R_METRICS = os.path.join(ROOT, "results", "S1_rigorous", "20261130-165231", "metrics.json")
A6_METRICS = os.path.join(ROOT, "results", "4d_C_A6sharp", "20261127-153308", "metrics.json")
PAR = (Fr(207, 50), Fr(667, 1250), Fr(3773, 10000), Fr(64670000000000))
REG_C = {"base": "2174143521563/500000000000", "iplus": "1553202849607/500000000000"}
LOWER_NAMES = ["s.a0/L", "s.sigma_S/(N^{3/4}L)", "i.i0+/L", "i.eps_I/(NL)", "eps_I.eps_A1", "eps_I.lam_sqrtN_8kapm",
               "eps_I.2X_Z", "eps_I.2X_h", "eps_I.2X_Theta", "j.J_Z", "j.J_H", "b.B_1", "b.B_2"]

ap = argparse.ArgumentParser()
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--progress", default=os.path.join(ROOT, "results", "_progress", "S1_ratios.txt"))
args = ap.parse_args()
OUT = os.path.abspath(args.out)
os.makedirs(OUT, exist_ok=False)
LOGF = open(os.path.join(OUT, "log.txt"), "w", encoding="utf-8", newline="\n")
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
    with open(args.progress, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"deney: S1_ratios{' (smoke)' if args.smoke else ''}\nkosu klasoru: {OUT}\nasama: {stage}\n"
                f"biten/toplam: {done}/{total} ({100 * frac:.1f}%)\nbaslangic: {START:%Y-%m-%d %H:%M:%S}\n"
                f"son guncelleme: {now:%Y-%m-%d %H:%M:%S}\nTAHMIN bitis (gozlenen hiza gore): {eta}\n"
                f"durum: {status}\n")


def sha(p):
    with open(p, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def load_make_lemma_iplus():
    src = open(S1R, encoding="utf-8").read()
    tree = ast.parse(src)
    fn = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "make_lemma_iplus"]
    assert len(fn) == 1
    seg = ast.get_source_segment(src, fn[0])
    T1 = [n for n in tree.body if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", None) == "T1"]
    assert len(T1) == 1
    t1src = ast.get_source_segment(src, T1[0])
    g = {"CA6": CA6, "C4": C4, "c": c, "arb": arb, "fmpq": fmpq,
         "PI": C4.PI, "E": C4.E, "ONE": C4.ONE, "ZERO": C4.ZERO,
         "SQPI": C4.SQPI, "S2P": C4.S2P, "SP2": C4.SP2, "N1": C4.N1}
    exec(compile(t1src, S1R, "exec"), g)
    exec(compile(seg, S1R, "exec"), g)
    return g["make_lemma_iplus"], hashlib.sha256(seg.encode("utf-8")).hexdigest(), t1src


iv2, A = C4.iv2, C4.A


def dec_up(x):
    return str(c.dec_up(x, 12))


def chain(K, n0, tolU, lemma, n0z_override=None):
    """CA6.C_at gövdesi (estar yok) + ön çarpan, N_*-terimi ve sharp sözlüğü."""
    bf, lf, kf, Nf = PAR
    lam, kap, Ns, b = A(lf), A(kf), A(Nf), A(bf)
    X0 = A(Fr(4 * 10 ** 18))
    kapm = kap - 1 / Ns.sqrt()
    n0z = n0["z"] if n0z_override is None else n0z_override
    U = lemma(lam, kap, kapm, n0["D1"], n0z, tol=arb(tolU))
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0z, "a1": U["a1"], "a0": U["a0"],
           "w": 1 / (lam * Ns.sqrt()) + C4.PI / kapm}
    sh = C4.sharp(par, K, Ns)
    m, _ = C4.mb(b, lam)
    eta = C4.eta_star(Ns, K["C2m"])
    pref = C4.F1(b) * K["F2"] / ((1 - eta) ** 2) / m
    x0t = C4.X0_term(Ns, X0)
    Cv = pref * sh["K"] + x0t
    return {"C": Cv, "pref": pref, "x0t": x0t, "sh": sh, "par": par, "U": U, "lam": lam, "Ns": Ns}


def analyse(name, K, n0, tolU, lemma):
    ch = chain(K, n0, tolU, lemma)
    Cv, pref, x0t, sh, par, lam, Ns = ch["C"], ch["pref"], ch["x0t"], ch["sh"], ch["par"], ch["lam"], ch["Ns"]
    a1 = par["a1"]
    Klead = lam * a1 ** 2 / 4
    Clead = pref * Klead
    rest = pref * (sh["K"] - Klead)
    R = {"C_interval": iv2(Cv), "C_rational_upper": dec_up(Cv), "a0": iv2(par["a0"]), "a1": iv2(a1),
         "prefactor": iv2(pref), "N_star_term": iv2(x0t), "K_plus_star": iv2(sh["K"]),
         "K_lead_lam_a1sq_over_4": iv2(Klead),
         "C_lead": iv2(Clead), "C_lead_upper_dec12": dec_up(Clead),
         "C_lead_over_C": iv2(Clead / Cv), "C_lead_over_C_pct": iv2(100 * Clead / Cv),
         "C_over_C_lead": iv2(Cv / Clead),
         "share_N_star_term_in_C_pct": iv2(100 * x0t / Cv),
         "share_lower_order_rest_in_C_pct": iv2(100 * rest / Cv),
         "share_one_minus_C_lead_over_C_pct": iv2(100 * (1 - Clead / Cv)),
         "split_check_Clead_plus_rest_plus_Nterm_minus_C": iv2(Clead + rest + x0t - Cv)}
    R["sharp"] = {"s": iv2(sh["s"]), "i": iv2(sh["i"]), "j": iv2(sh["j"]), "b": iv2(sh["b"]),
                  "s_terms": {k: iv2(v) for k, v in sh["s_terms"].items()},
                  "i_terms": {k: iv2(v) for k, v in sh["i_terms"].items()},
                  "eps_I_parts": {k: iv2(v) for k, v in sh["eps_I_parts"].items()},
                  "j_terms": {k: iv2(v) for k, v in sh["j_terms"].items()},
                  "b_terms": {k: iv2(v) for k, v in sh["b_terms"].items()},
                  "i0": iv2(sh["i0"]),
                  "a0_over_L_over_s_sharp_pct": iv2(100 * sh["s_terms"]["a0/L"] / sh["s"])}
    # tek-terim-silme payları (4d-15 kuralı)
    shares = {}
    for nm in LOWER_NAMES:
        Kx = C4.sharp(par, K, Ns, drop=frozenset([nm]))["K"]
        shares[nm] = {"share_of_K_pct": iv2(100 * (1 - Kx / sh["K"])),
                      "share_of_C_pct": iv2(100 * (1 - (pref * Kx + x0t) / Cv)),
                      "_C": 1 - (pref * Kx + x0t) / Cv}
    order = sorted(shares, key=lambda k: -float(c.exact_rat(shares[k]["_C"].mid())))
    top, second = order[0], order[1]
    top_strict = bool(shares[top]["_C"] > shares[second]["_C"])
    for k in shares:
        del shares[k]["_C"]
    R["drop_one_shares"] = shares
    R["drop_one_order_by_share_of_C"] = order
    R["largest_lower_order_term"] = top
    R["largest_strictly_greater_than_second_rigorous"] = top_strict
    R["second_largest_lower_order_term"] = second
    # term-değeri sırası (ölçüsüz karşılaştırma yalnız aynı nicelik içinde anlamlı; bilgi)
    # ζ tanısı
    chz = chain(K, n0, tolU, lemma, n0z_override=n0["D1"])
    Kz = chz["sh"]["K"]
    R["zeta_diag"] = {
        "rule": "4d-15: n0^zeta -> n0^{D1} hem Lemma 7.4 (a0) hem sharp'ta; pay_C = 1 - (pref*K_zeta + Nterm)/C (TANI, sinir DEGIL)",
        "a0_with_n0zeta_to_n0D1": iv2(chz["par"]["a0"]),
        "a0_minus": iv2(par["a0"] - chz["par"]["a0"]),
        "K_zeta": iv2(Kz),
        "share_zeta_in_K_pct": iv2(100 * (1 - Kz / sh["K"])),
        "share_zeta_in_C_pct": iv2(100 * (1 - (pref * Kz + x0t) / Cv)),
        "C_with_n0zeta_to_n0D1": iv2(chz["C"])}
    log(f"[{name}] C {Cv} -> {R['C_rational_upper']}; a0 {par['a0']}; C_lead {Clead}; C_lead/C {Clead / Cv}; "
        f"C/C_lead {Cv / Clead}; rest% {100 * rest / Cv}; Nterm% {100 * x0t / Cv}; zeta% "
        f"{R['zeta_diag']['share_zeta_in_C_pct']}; largest {top} (strict {top_strict}), second {second}")
    return R, ch


def main():
    with open(os.path.join(OUT, "command.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
    with open(os.path.join(OUT, "seeds.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(f"seed={args.seed} (deterministik; rastgele sayi kullanilmaz)\n")
    make_lemma_iplus, seg_sha, t1src = load_make_lemma_iplus()
    files = [HERE, S1R] + [os.path.join(NUM, f) for f in ("C_4d_A6sharp.py", "C_4d.py", "C_lean_sensitivity.py",
                                                           "constants_4d_pre.py")]
    with open(os.path.join(OUT, "env.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
                f"python-flint {flint.__version__}\narb hassasiyet (bit) {flint.ctx.prec}\n")
        for p in files:
            f.write(f"sha256 {p} {sha(p)}\n")
        f.write(f"sha256 make_lemma_iplus kaynak parcasi (S1_rigorous.py'den ast ile) {seg_sha}\n")
        f.write(f"T1 kaynak satiri: {t1src}\n")
        for p in (S1R_METRICS, A6_METRICS):
            f.write(f"sha256 (girdi) {p} {sha(p)}\n")
    log(f"S1_ratios basladi; smoke={args.smoke}; prec={flint.ctx.prec}")
    CL.PROG = None
    cfg = (dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3) if args.smoke else
           dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12))
    nst = 4
    progress("sabitler (K, n0)", 0, nst)
    K, info = CL.build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
    n0r = CL.n0_tol(cfg["tol0"], log)
    n0 = n0r["n0"]
    lam, kap, Ns = A(PAR[1]), A(PAR[2]), A(PAR[3])
    lemma_iplus = make_lemma_iplus(Ns)
    M = {"label": "A3 oranlari ve S5 denetimi (TANI; teorem sabiti DEGIL)", "smoke": args.smoke, "settings": cfg,
         "parameters": {"b": "207/50", "lambda": "667/1250", "kappa": "3773/10000", "N_star": "64670000000000"},
         "n0_D1": str(n0r["r"]["n0D1_rat"]), "n0_zeta": str(n0r["r"]["n0z_rat"]),
         "C2m_rational": info["C2m_rational"]}
    progress("base (eski zincir, regresyon)", 1, nst)
    Rb, chb = analyse("base", K, n0, cfg["tolU"], CA6.lemma_U_sharp)
    progress("iplus", 2, nst)
    Ri, chi = analyse("iplus", K, n0, cfg["tolU"], lemma_iplus)
    M["base_old_chain"] = Rb
    M["iplus_chain"] = Ri
    # karşılaştırmalar
    M["iplus_vs_base"] = {
        "C_new_rel_change_pct": iv2(100 * (chi["C"] - chb["C"]) / chb["C"]),
        "zeta_diag_note": "iplus'ta ζ tanisi: n0^zeta -> n0^{D1} yapilinca C_new'nun yuzde dususu = iplus_chain.zeta_diag.share_zeta_in_C_pct"}
    # regresyon
    if not args.smoke:
        reg = {
            "base_C_rational_upper_eq_ref": Rb["C_rational_upper"] == REG_C["base"],
            "iplus_C_rational_upper_eq_S1_rigorous": Ri["C_rational_upper"] == REG_C["iplus"],
        }
        S1 = json.load(open(S1R_METRICS, encoding="utf-8"))
        reg["iplus_a0_eq_S1_rigorous"] = Ri["a0"] == S1["scenarios"]["full"]["iplus"]["a0"]
        reg["iplus_s_sharp_eq_S1_rigorous"] = Ri["sharp"]["s"] == S1["scenarios"]["full"]["iplus"]["s_sharp"]
        reg["iplus_i_sharp_eq_S1_rigorous"] = Ri["sharp"]["i"] == S1["scenarios"]["full"]["iplus"]["i_sharp"]
        reg["base_a0_eq_S1_rigorous"] = Rb["a0"] == S1["scenarios"]["full"]["base"]["a0"]

        def rounds(ivl, digits, target):
            lo, hi = Fr(ivl[0]), Fr(ivl[1])
            q = Fr(1, 10 ** digits)
            # aralığın tamamı target'ın yuvarlama penceresinde mi
            return bool(Fr(target) - q / 2 <= lo and hi < Fr(target) + q / 2)

        reg["paper_values_reproduced"] = {
            "C_lead_1.7626": rounds(Rb["C_lead"], 4, "1.7626"),
            "C_lead_over_C_40.5pct": rounds(Rb["C_lead_over_C_pct"], 1, "40.5"),
            "C_over_C_lead_2.47": rounds(Rb["C_over_C_lead"], 2, "2.47"),
            "zeta_diag_28pct": rounds(Rb["zeta_diag"]["share_zeta_in_C_pct"], 0, "28"),
            "rule": "aralığın tamamı makaledeki değerin yuvarlama penceresinde [v - q/2, v + q/2)"}
        M["regression"] = reg
        M["regression_all_ok"] = all(v for k, v in reg.items() if isinstance(v, bool)) and all(
            v for k, v in reg["paper_values_reproduced"].items() if isinstance(v, bool))
    # S5
    progress("S5 denetimi", 3, nst)
    kapm = kap - 1 / Ns.sqrt()
    Ub = CA6.lemma_U_sharp(lam, kap, kapm, n0["D1"], n0["z"], tol=arb(cfg["tolU"]))
    skl = (kap * lam).sqrt()
    lhs = skl * Ub["curve_D1"]
    a0p = chi["par"]["a0"]
    s5 = {"sqrt_kl_times_curve_D1": iv2(lhs), "sqrt_kl_times_curve_D1_upper_dec12": dec_up(lhs),
          "a0_iplus": iv2(a0p), "a0_iplus_upper_dec12": dec_up(a0p),
          "intervals_overlap": bool(lhs.overlaps(a0p)),
          "upper_dec12_equal": dec_up(lhs) == dec_up(a0p),
          "curve_D1_unscaled": iv2(Ub["curve_D1"]),
          "a0_iplus_mid_minus_lhs_mid": float(c.exact_rat((a0p - lhs).mid())),
          "diff_interval": iv2(a0p - lhs),
          "source_curve_D1": "C_4d_A6sharp.lemma_U_sharp(... )['curve_D1'] canli, ayni n0 ve tolU"}
    # kayıtlı metrics ile de (4d_C_A6sharp, n0 ayni ise)
    A6 = json.load(open(A6_METRICS, encoding="utf-8"))
    stored = A6.get("lemma_U", {}).get("A6sharp", {}).get("curve_D1_natural")
    n0_used = (A6.get("n0", {}).get("n0_D1_used"), A6.get("n0", {}).get("n0_zeta_used"))
    s5["stored_4d_C_A6sharp"] = {"curve_D1_natural": stored, "n0_used": n0_used,
                                 "n0_same_as_this_run": n0_used == (M["n0_D1"], M["n0_zeta"])}
    if stored is not None:
        st = arb.union(arb(Fr(stored[0]).numerator) / Fr(stored[0]).denominator,
                       arb(Fr(stored[1]).numerator) / Fr(stored[1]).denominator)
        sl = skl * st
        s5["stored_4d_C_A6sharp"]["sqrt_kl_times_stored"] = iv2(sl)
        s5["stored_4d_C_A6sharp"]["overlaps_a0_iplus"] = bool(sl.overlaps(a0p))
        s1a0 = json.load(open(S1R_METRICS, encoding="utf-8"))["scenarios"]["full"]["iplus"]["a0"]
        s1i = arb.union(arb(Fr(s1a0[0]).numerator) / Fr(s1a0[0]).denominator,
                        arb(Fr(s1a0[1]).numerator) / Fr(s1a0[1]).denominator)
        s5["stored_4d_C_A6sharp"]["overlaps_a0_iplus_in_S1_rigorous_metrics"] = bool(sl.overlaps(s1i))
    M["S5_check"] = s5
    log(f"S5: sqrt(kl)*curve_D1 {lhs} ; a0' {a0p}; overlap {s5['intervals_overlap']}; dec12 eq {s5['upper_dec12_equal']}")
    M["seconds"] = round(time.time() - T0, 1)
    with open(os.path.join(OUT, "metrics.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(M, f, indent=1, ensure_ascii=False, default=str)
    ok = args.smoke or M.get("regression_all_ok")
    status = "bitti" if ok else "basarisiz: regresyon tutmadi (metrics.regression)"
    progress("bitti", nst, nst, status=status)
    log(f"bitti; durum {status}; {OUT}")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        progress("hata", 0, 1, status=f"basarisiz: {type(e).__name__}: {e}")
        log(f"BASARISIZ: {type(e).__name__}: {e}")
        raise
