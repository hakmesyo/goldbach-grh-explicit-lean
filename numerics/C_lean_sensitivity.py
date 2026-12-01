"""C'nin Lean'e uygun kaba kesimlere duyarliligi (duyarlilik olcumu, teorem sabiti DEGIL).

On kayit: results/4d_C_lean/<damga>/prereg.md (hesaptan once yazilir).
C_4d.py ve constants_4d_pre.py fonksiyonlari DEGISTIRILMEDEN cagrilir; yalniz heapq sayaci (kutu sayimi icin)
ve sup fonksiyonlarinin sarmalayicilari eklenir (algoritma ayni).

Calistirma (proje kokunden):
    <data>/venv/Scripts/python.exe -B code/numerics/C_lean_sensitivity.py \
        --out results/4d_C_lean/<damga> --progress results/_progress/4d_C_lean.txt --seed 0
Duman testi:
    ... --smoke --out results/4d_C_lean_smoke/<damga> --progress results/_progress/4d_C_lean_smoke.txt

Deterministiktir; --seed yalniz kayit icindir.
Parametreler SABIT: b = 207/50, lambda = 667/1250, kappa = 937/2000, N_* = 64670000000000, X0 = 4e18.
"""
import argparse
import heapq as _hq
import json
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import C_4d as C4  # noqa: E402
import constants_4d_pre as c  # noqa: E402
from flint import arb, fmpq  # noqa: E402

PI, E, ONE, ZERO = c.PI, c.E, c.ONE, c.ZERO
iv2, up, flu = C4.iv2, C4.up, C4.flu

B_FR, LAM_FR, KAP_FR, NS_FR = Fr(207, 50), Fr(667, 1250), Fr(937, 2000), Fr(64670000000000)
X0_FR = Fr(4 * 10 ** 18)
Q1, T1, XS, T1Z = 10 ** 13, 20, 1000, 20
QUAD_T, GAMMA1M = 40, 14
C_4D_REF = "25610976263/5000000000"
THRESH = {"le_5.1222": Fr(51222, 10000), "le_5.13": Fr(513, 100), "le_5.2": Fr(52, 10), "le_5.5": Fr(55, 10)}

# ------------------------------------------------------------ kutu sayaci (heapq sarmalayici; algoritma ayni)
CNT = {"push": 0, "pop": 0}


class CountingHeapq:
    @staticmethod
    def heappush(h, x):
        CNT["push"] += 1
        return _hq.heappush(h, x)

    @staticmethod
    def heappop(h):
        CNT["pop"] += 1
        return _hq.heappop(h)


c.heapq = CountingHeapq
C4.heapq = CountingHeapq
SUPLOG = []  # (ad, bolme sayisi, yaprak sayisi, degerlendirilen kutu)
_orig_sup_box, _orig_sup_1d, _orig_sup_cf = c.sup_box, c.sup_1d, C4.sup_cf


def _wrap(name, fn, initial_literal):
    def w(*a, **k):
        p0, q0 = CNT["push"], CNT["pop"]
        r = fn(*a, **k)
        pushes, pops = CNT["push"] - p0, CNT["pop"] - q0
        init = 1 if initial_literal else 0
        leaves = init + pushes - pops
        SUPLOG.append({"sup": name, "splits": leaves - 1, "leaves": leaves, "boxes_evaluated": init + pushes})
        return r
    return w


c.sup_box = _wrap("sup_box_2d", _orig_sup_box, False)   # tum itmeler heappush ile (son pop geri itilir)
c.sup_1d = _wrap("sup_1d", _orig_sup_1d, True)          # ilk kutu liste literali
C4.sup_cf = _wrap("sup_cf", _orig_sup_cf, True)

PROG = None
T0 = None
STAGE = {"done": 0, "total": 1}


def progress(stage, status="calisiyor"):
    if PROG is None:
        return
    now = time.time()
    d, t = STAGE["done"], STAGE["total"]
    frac = d / t if t else 1.0
    eta = ""
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(T0 + (now - T0) / frac).strftime("%Y-%m-%d %H:%M:%S")
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: 4d_C_lean\nasama: {stage}\nbiten/toplam: {d}/{t} ({100*frac:.1f}%)\n"
                f"baslangic: {datetime.fromtimestamp(T0).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"TAHMIN bitis (gozlenen hiza gore, adim sayisindan): {eta}\ndurum: {status}\n")


def dec(x):
    return float(c.exact_rat(x.mid())) if x.is_finite() else float("nan")


def num(x):
    """arb -> {interval (12 ondalik disa), upper_decimal}"""
    return {"interval": iv2(x), "upper_decimal": flu(x)}


# ------------------------------------------------------------ onbellekli hesaplar
EU, PSI, PPC, QUAD, N0, LU = {}, {}, {}, {}, {}, {}


def eu_cut(X, log):
    """Euler carpimlari (P = X) ve c_Lambda kismi toplami (M = X): constants_4d_pre.euler_and_clambda(X, X).
    Euler carpimlari p <= P dongusu M'den bagimsizdir; c_Lambda dongusu P'den bagimsizdir (ayni aritmetik sira)."""
    if X not in EU:
        assert X >= 2  # A4(e), L8(b), P5(c): her tam sayi P >= 2; L11: M >= e^{2/3}
        t = time.time()
        EU[X] = c.euler_and_clambda(X, X, log)
        log(f"euler_and_clambda({X},{X}) {time.time()-t:.1f}s, pi(X) = {EU[X]['n_primes']}")
    return EU[X]


def psi_and_pp(M, log):
    """psi(M) = sum_{n<=M} Lambda(n) (arb) ve #{n<=M: Lambda(n) != 0}."""
    if M not in PSI:
        t = time.time()
        pr = c.sieve(M).tolist()
        s = ZERO
        npp = 0
        for p in pr:
            k = 0
            pk = p
            while pk <= M:
                k += 1
                pk *= p
            npp += k
            s += k * arb(p).log()
        PSI[M], PPC[M] = s, {"n_primes_le_M": len(pr), "n_prime_powers_le_M": npp}
        log(f"psi({M}) in {s}; prime powers {npp}; {time.time()-t:.1f}s")
    return PSI[M], PPC[M]


def c_lambda(M, route, log):
    eu = eu_cut(M, log)
    part = eu["c_Lambda_partial"]
    Ma = arb(M)
    if route == "lemma":
        tail = eu["c_Lambda_tail"]  # 2(log M + 2)/sqrt M  (lemmas_4b L11 adim 2)
    elif route in ("cheb", "chebnopsi"):
        psi, _ = psi_and_pp(M, log)
        tail = 3 * arb(4).log() / Ma.sqrt() + 3 * (Ma.log() + 1) / Ma
        if route == "cheb":
            tail = tail - arb(psi.lower()) / (Ma * Ma.sqrt())
    else:
        raise ValueError(route)
    return part + tail, part, tail


def build_K(P, M, route, n, log):
    """C_4d.constants + quad_constants ile ayni giris kurali (ust uclar nokta; C2m 12 ondalik asagi)."""
    K = {}
    J = 8
    s = ZERO
    for j in range(J):
        s += (-arb(2) ** j).exp()
    K["cTheta"] = up(s + 2 * (-arb(2) ** J).exp())
    lam = c.von_mangoldt_small(80)
    ps = ZERO
    for nn in range(2, 81):
        if lam[nn] != 0:
            ps += lam[nn] * (-arb(nn)).exp()
    Ma = arb(80)
    K["ce"] = up(ps + (-Ma).exp() * (Ma.log() + 1 / Ma))
    euP = eu_cut(P, log)
    for k in ("c_8b", "c_half", "c_T", "c_g"):
        K[k] = up(euP[k])
    C2m_rat = c.dec_down(euP["C2_minus"], 12)
    K["C2m"] = arb(C2m_rat)
    cl, part, tail = c_lambda(M, route, log)
    K["cLambda"] = up(cl)
    K["cL11"] = up(cl + PI.log() + PI / 2 + arb(fmpq(76, 27)))
    K["f1"] = up(c.amax(ONE, K["ce"]))
    key = (str(K["cL11"]), n)
    if key not in QUAD:
        t = time.time()
        QUAD[key] = C4.quad_constants(K["cL11"], QUAD_T, n, GAMMA1M, log)
        log(f"quad n={n} {time.time()-t:.1f}s")
    qd = QUAD[key]
    K["z0"] = up(qd["z0"])
    K["J10"] = up(qd["J10"])
    K["d0"] = K["f1"] + K["z0"] + 2 * K["J10"]
    K["R1"] = K["f1"] + K["z0"] + K["J10"]
    K["F2"] = 1 / (K["C2m"] ** 2)
    info = {"C2m_rational": str(C2m_rat), "cLambda_partial": iv2(part), "cLambda_tail": iv2(tail),
            "n_primes_le_P": int(euP["n_primes"])}
    return K, info


def n0_tol(tol, log):
    if tol not in N0:
        SUPLOG.clear()
        nf = c.NONFINITE[0]
        t = time.time()
        r = C4.n0_split(Q1, T1, XS, T1Z, arb(tol), log)
        boxes = list(SUPLOG)
        N0[tol] = {"r": r, "n0": {"D1": arb(r["n0D1_rat"]), "z": arb(r["n0z_rat"])}, "boxes": boxes,
                   "nonfinite_forced_splits": c.NONFINITE[0] - nf, "seconds": round(time.time() - t, 1)}
        log(f"n0 tol={tol}: D1 {r['n0D1_rat']} z {r['n0z_rat']} boxes {boxes} ({time.time()-t:.1f}s)")
    return N0[tol]


def lemmaU(n0, tolU):
    key = (str(n0["D1"]), str(n0["z"]), tolU)
    if key not in LU:
        lam, kap, Ns = C4.A(LAM_FR), C4.A(KAP_FR), C4.A(NS_FR)
        kapm = kap - 1 / Ns.sqrt()
        SUPLOG.clear()
        U = C4.lemma_U(lam, kap, kapm, n0["D1"], n0["z"], tol=arb(tolU))
        LU[key] = (U, list(SUPLOG))
    return LU[key]


def C_eval(K, n0, tolU, estar=False):
    lam, kap, Ns, b = C4.A(LAM_FR), C4.A(KAP_FR), C4.A(NS_FR), C4.A(B_FR)
    X0 = C4.A(X0_FR)
    kapm = kap - 1 / Ns.sqrt()
    U, ubox = lemmaU(n0, tolU)
    par = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": n0["D1"], "n0z": n0["z"], "a1": U["a1"], "a0": U["a0"],
           "w": 1 / (lam * Ns.sqrt()) + PI / kapm}
    sh = C4.sharp(par, K, Ns)
    m, mbr = C4.mb(b, lam)
    eta = C4.eta_star(Ns, K["C2m"])
    f1v, f3v = C4.F1(b), 1 / m
    pref = f1v * K["F2"] / ((1 - eta) ** 2) * f3v
    x0t = C4.X0_term(Ns, X0)
    Cv = pref * sh["K"] + x0t
    out = {"C": Cv, "K": sh["K"], "a1": U["a1"], "a0": U["a0"], "eta": eta, "pref": pref, "ubox": ubox,
           "s": sh["s"], "i": sh["i"], "j": sh["j"], "b": sh["b"]}
    if estar:
        cond, _, _ = C4.conditions_cheap(lam, kap, Ns, b, X0, K["C2m"])
        fm = C4.Forms()
        Qs = C4.build_Q(par, K, fm)
        es = C4.check_Estar(Qs, fm, Ns.log(), list(range(len(fm.reg))))
        cond = dict(cond)
        cond["C6"] = bool(es["all_ok"])
        out["cond"] = cond
        out["Estar_perQ"] = es["Q"]
    return out


def add_C5(ev, n0r):
    r = n0r["r"]
    ev["cond"]["C5"] = bool(r["n0D1"].upper() <= arb(r["n0D1_rat"]) and r["n0z"].upper() <= arb(r["n0z_rat"]))


# ------------------------------------------------------------ senaryolar
def scenarios(smoke):
    S = []
    if smoke:
        base = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-6)
        S.append(("base", "taban(smoke)", base))
        S.append(("P_1e3", "E1", dict(base, P=10 ** 3)))
        S.append(("M_cheb_1e3", "E2'", dict(base, M=10 ** 3, route="cheb")))
        S.append(("quad_200", "E3", dict(base, n=200)))
        return S
    base = dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12)
    S.append(("base", "taban (4d)", base))
    for e in (3, 4, 5, 6, 8):
        S.append((f"P_1e{e}", "E1 Euler kesimi P", dict(base, P=10 ** e)))
    for e in (3, 4, 5, 8):
        S.append((f"M_lemma_1e{e}", "E2 c_Lambda M (lemma)", dict(base, M=10 ** e)))
    for e in (3, 4, 5, 8):
        S.append((f"M_cheb_1e{e}", "E2' c_Lambda M (Chebyshev+Abel)", dict(base, M=10 ** e, route="cheb")))
    for e in (3, 4, 5, 8):
        S.append((f"M_chebnopsi_1e{e}", "E2' c_Lambda M (Chebyshev+Abel, psi(M) terimi yok)",
                  dict(base, M=10 ** e, route="chebnopsi")))
    for n in (200, 1000, 5000, 200000):
        S.append((f"quad_{n}", "E3 kareleme n", dict(base, n=n)))
    for t in (1e-3, 1e-4, 1e-6):
        S.append((f"tol_{t:.0e}", "E4 tolerans", dict(base, tol0=t, tolU=t)))
    coarse = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)
    mid = dict(P=10 ** 5, M=10 ** 5, route="lemma", n=5000, tol0=1e-4, tolU=1e-4)
    S.append(("composite_coarse_lemma", "bilesik: tumu kaba", coarse))
    S.append(("composite_coarse_cheb", "bilesik: tumu kaba (c_Lambda Chebyshev)", dict(coarse, route="cheb")))
    S.append(("composite_mid_lemma", "bilesik: orta", mid))
    S.append(("composite_mid_cheb", "bilesik: orta (c_Lambda Chebyshev)", dict(mid, route="cheb")))
    return S


GROUPS = {"c_8b": ["c_8b"], "c_half": ["c_half"], "c_T": ["c_T"], "c_g": ["c_g"], "C2m(F2,eta)": ["C2m", "F2"],
          "cL11_only": ["cL11"], "quad(z0,J10,d0,R1)": ["z0", "J10", "d0", "R1"]}
CONST_KEYS = ["c_8b", "c_half", "c_T", "c_g", "C2m", "F2", "cLambda", "cL11", "z0", "J10", "d0", "R1"]


def main():
    global PROG, T0
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default="results/_progress/4d_C_lean.txt")
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--seed", type=int, default=0, help="kullanilmiyor (deterministik)")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    PROG, T0 = args.progress, time.time()
    c.PROGRESS_PATH = None
    C4.PROG = None
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    log(f"4d_C_lean basladi {datetime.now().isoformat()} prec={c.ctx.prec} args={vars(args)}")
    S = scenarios(args.smoke)
    STAGE["total"] = len(S) + 1
    progress("baslangic")
    res = {}
    Kc = {}
    for i, (name, axis, cfg) in enumerate(S):
        STAGE["done"] = i
        progress(f"senaryo {name}")
        t = time.time()
        K, info = build_K(cfg["P"], cfg["M"], cfg["route"], cfg["n"], log)
        n0r = n0_tol(cfg["tol0"], log)
        ev = C_eval(K, n0r["n0"], cfg["tolU"], estar=True)
        add_C5(ev, n0r)
        Kc[name] = (K, n0r, cfg)
        _, ppM = psi_and_pp(cfg["M"], log)
        res[name] = {"axis": axis, "cfg": cfg, "K": K, "info": info, "ev": ev, "n0r": n0r, "ppM": ppM,
                     "seconds": round(time.time() - t, 1)}
        log(f"[{name}] C in {ev['C']} cond {ev['cond']} ({time.time()-t:.1f}s)")
    STAGE["done"] = len(S)
    progress("ayristirma ve kayit")

    Kb, n0b, cfgb = Kc["base"]
    evb = res["base"]["ev"]
    Cb_up = up(evb["C"])
    base_rat = str(c.dec_up(evb["C"], 12))
    base_ok = (base_rat == C_4D_REF) if not args.smoke else None
    log(f"taban C rasyonel ust {base_rat}; 4d ile ayni: {base_ok}")

    rows = []
    out_sc = {}
    for name, axis, cfg in S:
        r = res[name]
        ev, K = r["ev"], r["K"]
        Cv = ev["C"]
        Cup = up(Cv)
        dC = Cup - Cb_up
        cond_ok = all(ev["cond"].values())
        thr = {k: (bool(Cv.upper() <= C4.A(v)) if cond_ok else "gecerli degil") for k, v in THRESH.items()}
        consts = {}
        for k in CONST_KEYS:
            consts[k] = {"value": iv2(K[k]), "base": iv2(Kb[k]), "abs_change": dec(up(K[k]) - up(Kb[k])),
                         "rel_change": dec((up(K[k]) - up(Kb[k])) / up(Kb[k]))}
        for k, kb in (("n0_D1", "D1"), ("n0_zeta", "z")):
            v, vb = r["n0r"]["n0"][kb], n0b["n0"][kb]
            consts[k] = {"value": str(c.exact_rat(v.mid())), "base": str(c.exact_rat(vb.mid())),
                         "abs_change": dec(v - vb), "rel_change": dec((v - vb) / vb)}
        for k in ("a1", "a0", "K", "eta"):
            v, vb = up(ev[k]), up(evb[k])
            consts[k if k != "K" else "K_plus_star"] = {"value": iv2(ev[k]), "base": iv2(evb[k]),
                                                       "abs_change": dec(v - vb), "rel_change": dec((v - vb) / vb)}
        # ayristirma: yalniz bir grup senaryo degerinde
        attr = {}
        for g, keys in GROUPS.items():
            Km = dict(Kb)
            for k in keys:
                Km[k] = K[k]
            Cm = C_eval(Km, n0b["n0"], cfgb["tolU"])["C"]
            attr[g] = dec(up(Cm) - Cb_up)
        if (cfg["tol0"], cfg["tolU"]) != (cfgb["tol0"], cfgb["tolU"]):
            Cm = C_eval(Kb, r["n0r"]["n0"], cfg["tolU"])["C"]
            attr["tolerance(n0,a1,a0)"] = dec(up(Cm) - Cb_up)
        else:
            attr["tolerance(n0,a1,a0)"] = 0.0
        sum_attr = sum(attr.values())
        nb = r["n0r"]["boxes"]
        lean = {"n_primes_le_P": r["info"]["n_primes_le_P"], "M": cfg["M"],
                "n_primes_le_M": r["ppM"]["n_primes_le_M"], "n_prime_powers_le_M": r["ppM"]["n_prime_powers_le_M"],
                "quad_subintervals_z0_[e,T]": cfg["n"], "quad_subintervals_J10_[0,T]": cfg["n"],
                "quad_subintervals_total": 2 * cfg["n"],
                "n0_boxes": nb, "n0_D1_nonfinite_forced_splits": r["n0r"]["nonfinite_forced_splits"],
                "lemmaU_boxes": ev["ubox"],
                "boxes_leaves_total": sum(b["leaves"] for b in nb) + sum(b["leaves"] for b in ev["ubox"])}
        rec = {"axis": axis, "settings": {"P": cfg["P"], "M": cfg["M"], "cLambda_route": cfg["route"],
                                          "quad_n": cfg["n"], "tol_n0": cfg["tol0"], "tol_lemmaU": cfg["tolU"]},
               "C_interval": iv2(Cv), "C_rational_upper": str(c.dec_up(Cv, 12)), "C_upper_decimal": flu(Cv),
               "dC_abs": dec(dC), "dC_rel": dec(dC / Cb_up),
               "conditions_C1_C7": ev["cond"], "all_conditions_ok": cond_ok,
               "Estar_perQ": ev["Estar_perQ"], "thresholds": thr,
               "constants": consts, "C2m_rational": r["info"]["C2m_rational"],
               "cLambda_partial": r["info"]["cLambda_partial"], "cLambda_tail": r["info"]["cLambda_tail"],
               "attribution_dC_one_group_at_a_time": attr, "attribution_sum": sum_attr,
               "attribution_sum_minus_dC": sum_attr - dec(dC),
               "lean_indicators": lean, "seconds": r["seconds"]}
        out_sc[name] = rec
        rows.append([name, axis, cfg["P"], cfg["M"], cfg["route"], cfg["n"], cfg["tol0"], cfg["tolU"],
                     rec["C_interval"][0], rec["C_interval"][1], rec["C_rational_upper"], f"{rec['dC_abs']:.6e}",
                     f"{rec['dC_rel']:.6e}", cond_ok] + [thr[k] for k in THRESH] +
                    [lean["n_primes_le_P"], lean["n_prime_powers_le_M"], lean["quad_subintervals_total"],
                     lean["boxes_leaves_total"]])
        log(f"{name}: C<= {rec['C_rational_upper']} dC={rec['dC_abs']:.4e} ({rec['dC_rel']:.3e}) thr={thr} attr={attr}")

    # en hassas sabit (on kayit kurali): tumu kaba senaryosunda tek basina en buyuk dC
    sens = {}
    for sc in [n for n, _, _ in S if n != "base"]:
        a = out_sc[sc]["attribution_dC_one_group_at_a_time"]
        sens[sc] = max(a, key=lambda k: a[k])
    most = sens.get("composite_coarse_lemma")
    M_ = {"meta": {"experiment": "4d_C_lean", "smoke": args.smoke, "prec_bits": c.ctx.prec, "args": vars(args),
                   "fixed": {"b": "207/50", "lambda": "667/1250", "kappa": "937/2000", "N_star": "64670000000000",
                             "X0": "4000000000000000000", "q1_t1_xstar": [Q1, T1, XS], "t1_zeta": T1Z,
                             "quad_T": QUAD_T, "gamma1m_split": GAMMA1M},
                   "prereg": "prereg.md (bu klasor)",
                   "note": "DUYARLILIK OLCUMU, TEOREM SABITI DEGIL. C her senaryoda kutulu formulun titiz arb ust siniri.",
                   "box_count_rule": "splits = bolme (pop) sayisi; leaves = son bolumlemedeki kutu sayisi; boxes_evaluated = ust siniri hesaplanan kutu sayisi"},
         "base": {"C_rational_upper": base_rat, "matches_4d_C_rational_upper": base_ok, "ref_4d": C_4D_REF},
         "scenarios": out_sc,
         "most_sensitive_group": {"rule": "tumu kaba (composite_coarse_lemma) senaryosunda tek basina en buyuk dC veren grup",
                                  "composite_coarse_lemma": most, "per_scenario": sens},
         "thresholds_rule": "C_ust <= esik (arb ust ucu, kesin); yalniz (C1)-(C7) tutuyorsa"}
    with open(os.path.join(args.out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M_, f, indent=2, ensure_ascii=False)
    with open(os.path.join(args.out, "table.csv"), "w", encoding="utf-8") as f:
        f.write("scenario,axis,P,M,cLambda_route,quad_n,tol_n0,tol_lemmaU,C_lower,C_upper,C_rational_upper,dC_abs,dC_rel,"
                "all_conditions_ok," + ",".join(THRESH) +
                ",n_primes_le_P,n_prime_powers_le_M,quad_subintervals_total,box_leaves_total\n")
        for r in rows:
            f.write(",".join(f'"{x}"' if isinstance(x, str) and "," in x else str(x) for x in r) + "\n")
    STAGE["done"] = STAGE["total"]
    status = "bitti" if (args.smoke or base_ok) else "basarisiz: taban 4d degerini uretmedi"
    progress("bitti", status=status)
    log(f"bitti {datetime.now().isoformat()} toplam {time.time()-T0:.1f}s; durum: {status}")


if __name__ == "__main__":
    main()
