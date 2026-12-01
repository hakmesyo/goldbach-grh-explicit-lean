"""Faz 5 adim 2a ek olcum: 2b hipotez degerleri icin pay (slack). TANI; Lean sertifikasi DEGIL.

Adim 2a'nin Lean girdileriyle (Euler P = 10^4, c_Theta, c_e <= 1, c_Lambda <= 16, a1 = Lemma U sertifikasi n0D1'e bagli
yeniden hesaplanir) C'yi arb ile hesaplar ve her 2b girdisi (n0D1, n0z, a0, z0, J10) icin, digerleri hipotez degerinde
iken C <= 513/100'u koruyan en buyuk degeri ikili arama ile bulur; ayrica hepsini ayni goreli oranla buyutme payini.
a1, n0D1 degistikce Lemma U'nun kapali bicimiyle (max(phi1(u-), phi1(cbar)), arb) yeniden hesaplanir; Lean'deki
sertifika ayni degerin ustune 1e-9 goreli pay koyar (ihmal edilir, ayrica raporlanir).

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/numerics/lean_certs/slack_2b.py --out results/faz5_step2a_slack/<damga>
"""
import argparse
import json
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..")))
from flint import arb, fmpq  # noqa: E402

import C_4d as C4  # noqa: E402
import gen_euler as ge  # noqa: E402
import gen_sharp as gs  # noqa: E402
from check_sharp import C_from  # noqa: E402
from dsl import A  # noqa: E402


def a1_closed(n0D1):
    lam, kap, Ns = C4.A(Fr(667, 1250)), C4.A(Fr(937, 2000)), C4.A(Fr(64670000000000))
    kapm = kap - 1 / Ns.sqrt()
    cbar = 2 * C4.PI * lam / (kapm * kapm)
    cA = C4.SQPI * n0D1 + C4.S2P * C4.N1
    cB = C4.SP2 * C4.N1

    def phi1(u):
        return (cA + cB * (1 + u)) / (1 + u * u).root(4)
    al, be = cA + cB, cB
    D1 = al * al - 8 * be * be
    vals = [phi1(arb(0)), phi1(cbar)]
    if D1 > 0:
        um = (al - D1.sqrt()) / (2 * be)
        if um > 0 and um < cbar:
            vals.append(phi1(um))
    m = vals[0]
    for v in vals[1:]:
        m = C4.c.amax(m, v)
    return (kap * lam).sqrt() * m / 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    logf = open(os.path.join(a.out, "log.txt"), "w", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
    t0 = time.time()
    log(f"slack_2b basladi {datetime.now().isoformat()}")
    _, _, _, res, _ = ge.build()
    fin = {k: v["final"] for k, v in res.items()}
    H = dict(gs.HYP)
    cL11 = arb(16) + C4.PI.log() + C4.PI / 2 + arb(fmpq(76, 27))

    def C_of(h):
        K = {"cTheta": A(Fr(5218659386, 10 ** 10)), "ce": arb(1), "f1": arb(1), "c_8b": A(fin["c8b"]),
             "c_half": A(fin["chalf"]), "c_T": A(fin["cT"]), "c_g": A(fin["cg"]), "C2m": A(fin["C2m"]),
             "cL11": cL11, "z0": A(h["z0"]), "J10": A(h["J10"])}
        K["d0"] = K["f1"] + K["z0"] + 2 * K["J10"]
        K["R1"] = K["f1"] + K["z0"] + K["J10"]
        n0 = A(h["n0D1"])
        par = {"n0D1": n0, "n0z": A(h["n0z"]), "a1": a1_closed(n0), "a0": A(h["a0"])}
        Cv, _, _, _ = C_from(K, par)
        return Cv
    CA = Fr(513, 100)
    base = C_of(H)
    log(f"C (2b hipotezleri, arb) = {base}")
    out = {"C_at_hypotheses_arb_upper": float(C4.flu(base)), "C_A": 5.13, "per_input_max_value_keeping_C_le_C_A": {},
           "uniform_relative_increase_max": None}
    for k in ("n0D1", "n0z", "a0", "z0", "J10"):
        lo, hi = Fr(1), Fr(4)
        for _ in range(60):
            mid = (lo + hi) / 2
            h = dict(H)
            h[k] = H[k] * mid
            if C_of(h).upper() <= A(CA):
                lo = mid
            else:
                hi = mid
        out["per_input_max_value_keeping_C_le_C_A"][k] = {
            "hypothesis": str(H[k]), "hypothesis_float": float(H[k]), "max_factor": float(lo),
            "max_value_float": float(H[k] * lo), "relative_slack": float(lo - 1)}
        log(f"{k}: max carpan {float(lo):.9f} (deger {float(H[k] * lo):.9f})")
    lo, hi = Fr(1), Fr(2)
    for _ in range(60):
        mid = (lo + hi) / 2
        h = {k: v * mid for k, v in H.items()}
        if C_of(h).upper() <= A(CA):
            lo = mid
        else:
            hi = mid
    out["uniform_relative_increase_max"] = float(lo - 1)
    log(f"tum 2b girdileri ayni oranla: en fazla +{float(lo - 1):.6e} goreli")
    out["note"] = ("TANI (arb), Lean sertifikasi DEGIL. a1 kapali bicimle (Lean'de +1e-9 goreli pay ve 18 basamak "
                   "yuvarlama; etkisi results/faz5_step2a/20261127-000749/check.json lean_rounding_loss ~1e-9).")
    out["seconds"] = round(time.time() - t0, 1)
    with open(os.path.join(a.out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    log(f"bitti {datetime.now().isoformat()} ({out['seconds']} s)")


if __name__ == "__main__":
    main()
