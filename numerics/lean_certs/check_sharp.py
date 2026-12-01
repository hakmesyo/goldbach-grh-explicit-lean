"""Faz 5 adim 2a: capraz kontrol ve kayip butcesi (sayisal, arb).

(1) Transkripsiyon kontrolu: gen_sharp DSL agacinin arb degeri (girdiler = Lean'deki ust sinirlar) ile C_4d.sharp /
    eta_star / X0_term / mb / F1'in ayni girdilerle arb degeri karsilastirilir.
(2) "Tumu kaba" senaryo degeri C_4d fonksiyonlariyla, metrics.json'daki kaba sabitlerle (ust uclar) yeniden hesaplanir.
(3) Kayip butcesi: kaba senaryodan Lean girdilerine tek tek gecis (grup basina Delta C) + Lean rasyonel yuvarlama kaybi
    (Lean'de kanitlanan ust sinir - ayni girdilerle arb degeri).
"""
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..")))
from flint import arb, fmpq  # noqa: E402

import C_4d as C4  # noqa: E402
import constants_4d_pre as c  # noqa: E402
from dsl import A  # noqa: E402
import params  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
COARSE = os.path.join(ROOT, "results", "4d_C_lean", "20261126-231232", "metrics.json")


def fr(s):
    p, _, q = s.partition("/")
    return Fr(int(p), int(q) if q else 1)


def C_from(K, par):
    """C_4d.C_eval ile ayni bilesim (Lean'in kullandigi F1, F3 ust sinirlari degil, arb degerleri)."""
    lam, kap, Ns, b = C4.A(Fr(667, 1250)), C4.A(params.P()["kap"]), C4.A(Fr(64670000000000)), C4.A(Fr(207, 50))
    X0 = C4.A(Fr(4 * 10 ** 18))
    kapm = kap - 1 / Ns.sqrt()
    p = {"lam": lam, "kap": kap, "Ns": Ns, "n0D1": par["n0D1"], "n0z": par["n0z"], "a1": par["a1"], "a0": par["a0"],
         "w": 1 / (lam * Ns.sqrt()) + C4.PI / kapm}
    sh = C4.sharp(p, K, Ns)
    m, _ = C4.mb(b, lam)
    eta = C4.eta_star(Ns, K["C2m"])
    F2 = 1 / K["C2m"] ** 2
    Cv = C4.F1(b) * F2 / ((1 - eta) ** 2) / m * sh["K"] + C4.X0_term(Ns, X0)
    return Cv, sh, eta, F2


def run(gen_out, eres):
    out = {}
    co = json.load(open(COARSE, encoding="utf-8"))["scenarios"]["composite_coarse_lemma"]
    cc = co["constants"]
    up = lambda k: A(fr(cc[k]["value"][1]))  # noqa: E731
    # Surum 1.3: kappa'dan bagimsiz kaba sabitler (c_8b, c_1/2, c_T, c_g, c_L11, z0, J10, C2m) ayni ayarli (P = M = 10^4,
    # n = 1000, tau = 1e-3) 4d_C_lean senaryosundan; a1, a0 (a0-natural), n0^{D1} ve C ust ucu A6-natural kosusunun ayni
    # ayarli senaryosundan (yeni parametre noktasi).
    co_v = None
    if params.P()["version"] != "1.1":
        Mv = json.load(open(os.path.join(ROOT, params.P()["coarse_ref"]), encoding="utf-8"))
        co_v = Mv["A6sharp_extra"]["scenarios"]["composite_coarse_lemma"]
        assert co_v["C2m_rational"] == co["C2m_rational"] and co_v["settings"]["P"] == 10 ** 4
    # --- kaba senaryo girdileri (ust uclar; C2m alt uc)
    Kc = {"cTheta": None, "ce": None}
    # cTheta, ce, f1: C_4d ile ayni sekilde
    J = 8
    s = arb(0)
    for j in range(J):
        s += (-arb(2) ** j).exp()
    Kc["cTheta"] = C4.up(s + 2 * (-arb(2) ** J).exp())
    lamv = c.von_mangoldt_small(80)
    ps = arb(0)
    for nn in range(2, 81):
        if lamv[nn] != 0:
            ps += lamv[nn] * (-arb(nn)).exp()
    Ma = arb(80)
    Kc["ce"] = C4.up(ps + (-Ma).exp() * (Ma.log() + 1 / Ma))
    Kc["f1"] = arb(1)
    for k in ("c_8b", "c_half", "c_T", "c_g", "cL11", "z0", "J10"):
        Kc[k] = up(k)
    Kc["C2m"] = A(fr(co["C2m_rational"]))
    Kc["d0"] = Kc["f1"] + Kc["z0"] + 2 * Kc["J10"]
    Kc["R1"] = Kc["f1"] + Kc["z0"] + Kc["J10"]
    H = gen_out["hyp"]
    # kaba senaryo n0 degerleri (results/4d_C_lean/20261126-231232/log.txt, "n0 tol=0.001")
    parc = {"n0D1": A(Fr(372629, 500000)), "n0z": A(Fr(3091053, 500000)), "a1": up("a1"), "a0": up("a0")}
    if co_v is not None:
        sv = co_v["A6sharp@new_selected"]
        parc = {"n0D1": A(fr(co_v["n0_D1"])), "n0z": A(fr(co_v["n0_zeta"])), "a1": A(fr(sv["a1"][1])),
                "a0": A(fr(sv["a0"][1]))}
        out["coarse_source"] = params.P()["coarse_ref"] + " -> A6sharp_extra.scenarios.composite_coarse_lemma"
    Cc, _, _, _ = C_from(Kc, parc)
    out["coarse_recomputed_C_upper"] = float(C4.flu(Cc))
    out["coarse_reported_C_upper"] = float(fr(co["C_rational_upper"] if co_v is None
                                              else co_v["A6sharp@new_selected"]["C_rational_upper"]))
    out["coarse_note"] = ("yeniden hesap a1, a0 icin metrics.json ust uclarini (nokta) kullanir; senaryo kosusu arb "
                          "araliklarini kullanmisti -> kucuk fark beklenir (aralik genisligi)")
    # --- Lean girdileri
    fin = {k: v["final"] for k, v in eres.items()}
    b = gen_out["bounds"]
    a1u = fr(b["a1"]["upper"])
    cL11_lean = arb(16) + C4.PI.log() + C4.PI / 2 + arb(fmpq(76, 27))
    KL = {"cTheta": A(Fr(5218659386, 10 ** 10)), "ce": arb(1), "f1": arb(1), "c_8b": A(fin["c8b"]),
          "c_half": A(fin["chalf"]), "c_T": A(fin["cT"]), "c_g": A(fin["cg"]), "C2m": A(fin["C2m"]),
          "cL11": cL11_lean, "z0": A(H["z0"]), "J10": A(H["J10"])}
    KL["d0"] = KL["f1"] + KL["z0"] + 2 * KL["J10"]
    KL["R1"] = KL["f1"] + KL["z0"] + KL["J10"]
    parL = {"n0D1": A(H["n0D1"]), "n0z": A(H["n0z"]), "a1": A(a1u), "a0": A(H["a0"])}
    CL, shL, etaL, F2L = C_from(KL, parL)
    out["lean_inputs_arb_C"] = [float(C4.flu(CL)), str(CL)]
    # --- DSL agacinin arb degeri (ayni girdiler) -> transkripsiyon kontrolu
    D = {x.name: x for x in gen_out["D"]}
    env = {"vars": {"n0D1": A(H["n0D1"]), "n0z": A(H["n0z"]), "a1": A(a1u), "a0": A(H["a0"]), "z0": A(H["z0"]),
                    "J10": A(H["J10"])}, "params": {}, "memo": {}}
    tr = {}
    for nm, ref in (("Kp", shL["K"]), ("s", shL["s"]), ("i", shL["i"]), ("j", shL["j"]), ("b", shL["b"]),
                    ("eta", etaL), ("F2", F2L)):
        v = D[nm].arb(env)
        diff = v - ref
        tr[nm] = {"dsl": float(v.mid()), "C_4d": float(ref.mid()),
                  "abs_diff_upper": float(C4.flu(abs(diff))), "overlap": bool(v.overlaps(ref))}
    out["transcription_check"] = tr
    out["transcription_ok"] = all(t["overlap"] and t["abs_diff_upper"] < 1e-25 for t in tr.values())
    # --- Lean rasyonel yuvarlama kaybi: Lean ust siniri - arb (ayni girdiler)
    out["lean_rounding_loss"] = float(fr(b["C_composed_upper"])) - float(C4.flu(CL))
    # --- grup basina gecis: kaba -> Lean (tek tek)
    att = {}

    def with_(Kmod, parmod):
        Cv, _, _, _ = C_from(Kmod, parmod)
        return float(C4.flu(Cv)) - float(C4.flu(Cc))
    groups = {
        "a1 (Lemma U sertifikasi; kaba tol 1e-3 -> parcali teget)": ({}, {"a1": A(a1u)}),
        "c_Lambda (cL11): 1.709 -> 16": ({"cL11": cL11_lean}, {}),
        "c_e: 0.18 -> 1": ({"ce": arb(1)}, {}),
        "c_Theta (J=6 + geometrik kuyruk)": ({"cTheta": A(Fr(5218659386, 10 ** 10))}, {}),
        "c_8b": ({"c_8b": A(fin["c8b"])}, {}),
        "c_1/2 (sqrt p tabani 1e-9)": ({"c_half": A(fin["chalf"])}, {}),
        "c_T": ({"c_T": A(fin["cT"])}, {}),
        "c_g": ({"c_g": A(fin["cg"])}, {}),
        "C2m (F2, eta)": ({"C2m": A(fin["C2m"])}, {}),
        "2b: n0D1 -> 2b degeri (a1 sabit, kaba)": ({}, {"n0D1": A(H["n0D1"])}),
        "2b: a0 -> 2b siniri": ({}, {"a0": A(H["a0"])}),
        "2b: z0 -> 2b siniri": ({"z0": A(H["z0"])}, {}),
        "2b: J10 -> 2b siniri (c_L11 Lean ust ucunda)": ({"J10": A(H["J10"])}, {}),
    }
    for g, (km, pm) in groups.items():
        K2 = dict(Kc)
        K2.update(km)
        K2["d0"] = K2["f1"] + K2["z0"] + 2 * K2["J10"]
        K2["R1"] = K2["f1"] + K2["z0"] + K2["J10"]
        p2 = dict(parc)
        p2.update(pm)
        att[g] = with_(K2, p2)
    out["dC_one_group_at_a_time_from_coarse"] = att
    out["dC_total_arb_coarse_to_lean_inputs"] = float(C4.flu(CL)) - float(C4.flu(Cc))
    out["lean_certified_C_upper"] = float(fr(b["C_composed_upper"]))
    out["margin_C_A_minus_lean_upper"] = float(params.P()["CA"] - fr(b["C_composed_upper"]))
    out["prereg_budget_total"] = (3043186771 / 10 ** 12 if co_v is None
                                  else float(params.P()["CA"] - fr(co_v["A6sharp@new_selected"]["C_rational_upper"])))
    out["lean_minus_coarse_reported"] = float(fr(b["C_composed_upper"])) - out["coarse_reported_C_upper"]
    return out
