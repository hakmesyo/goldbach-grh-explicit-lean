"""Faz 4d-on ek: (G)'nin ikiye bolunmesi (<internal> part3 C-1, <internal> istegi). Titiz aralik (arb).

Uc deger ayri anahtarlarla:
 (i)   n0_combined : Lemma G'(2) birlesik tanim (constants_4d_pre.n0_config ile ayni).
 (ii)  n0_D1       : sup_{q>=3, t>=0} [N^{+,+1}_q(t) - n1 t G]^+/G, G = log(q(t+e)), n1 = 1/pi (D1 = BMOR Thm 1.1).
                     Indirgeme = Lemma G'(2) ispatinin D1 adimlari: kutu [3,q1]x[0,t1] + tau_I (adim 2) + tau_II (adim 4).
 (iii) n0_zeta     : sup_{t>=0} [2N^+_zeta(t) - n1 t log(t+e)]^+/log(t+e) (D2 = Bellotti-Wong ikinci tahmin; t<e: N^+_zeta(e)).
                     Indirgeme: [0,t1] uzerinde 1-boyutlu titiz sup + t>t1 icin (F3): pay <= R_zeta(t1)^+, payda >= 1.
 Ayrica N^+_zeta(e).

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/numerics/n0_split_4d_pre.py --out results/4d_pre_n0split/<damga>
"""
import argparse
import json
import os
import sys
import time
from datetime import datetime

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import constants_4d_pre as c  # noqa: E402
from flint import arb, fmpq  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--combined", default="3:10:100", help="(i) q1:t1:x*")
    ap.add_argument("--d1", default="10000000000000:20:1000", help="(ii) q1:t1:x*")
    ap.add_argument("--zeta-t1", type=int, default=20, help="(iii) t1")
    ap.add_argument("--tol", type=float, default=1e-6)
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default="results/_progress/4d_pre_n0split.txt")
    ap.add_argument("--seed", type=int, default=0, help="kullanilmiyor (deterministik)")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    c.PROGRESS_PATH = args.progress
    c.T_START = time.time()
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s)
        logf.write(s + "\n")
        logf.flush()

    tol = arb(args.tol)
    S = lambda x: [str(c.dec_down(x)), str(c.dec_up(x))]  # noqa: E731
    log(f"n0_split basladi {datetime.now().isoformat()} args={vars(args)}")
    out = {"meta": {"experiment": "4d_pre_n0split", "prec_bits": c.ctx.prec, "args": vars(args),
                    "note": "ara sabitler, C degil; C/a_1 HESAPLANMADI",
                    "source": "lemmas_4c_part3.md §4 Lemma G'; critic part3 C-1 (iki parcali (G)); D1 = BMOR Thm 1.1, D2 = Bellotti-Wong Thm 1.1 ikinci tahmin (literature.md Tur 8)"}}

    # N^+_zeta(e)
    out["N_plus_zeta_e"] = {"interval": S(c.NZ_E), "formula": "max(0, e/(2pi) log(1/(2pi)) + 0.11200 + 0.12567*0 + 3.77417)",
                            "direction": "iki yonlu kapsama"}
    log(f"N+_zeta(e) in {c.NZ_E}")

    # (i) birlesik
    q1, t1, xs = map(int, args.combined.split(":"))
    n0, entries, active, ll, pt, aux = c.n0_config(q1, t1, xs, tol, log)
    out["n0_combined"] = {"q1": q1, "t1": t1, "x_star": xs, "interval": S(n0), "rational_upper": str(c.dec_up(n0, 6)),
                          "active_entry": active, "argmax_logq_t": pt,
                          "entries": {k: S(v) for k, v in entries.items()}, "direction": "ust"}

    # (ii) n0^D1
    q1, t1, xs = map(int, args.d1.split(":"))
    q1a, t1a, xsa = arb(fmpq(q1)), arb(fmpq(t1)), arb(fmpq(xs))
    c.D1_ONLY = True
    nf0 = c.NONFINITE[0]
    lo, ub, pt, it = c.sup_box(q1a.log(), t1a, tol, log, max_iter=5_000_000)
    c.D1_ONLY = False
    box = arb.union(lo, ub)
    sub = t1a / c.PI * c.LOG2PIE
    a_lo, a_ub = c.sup_1d(lambda x: c.pos(c.Ecal(x) + c.q("0.25") - sub) / x, arb(1), xsa, tol)
    tauI = c.amax(arb.union(a_lo, a_ub), c.C22737 + 2 * (1 + xsa).log() / xsa)
    x1 = (q1a * c.E).log()
    tauII = 5 / (7 * c.PI) + c.C22737 + 2 * (1 + x1).log() / x1
    d1 = {"box_q3_q1_t0_t1": box, "tau_I": tauI, "tau_II": tauII}
    nD1 = box
    for v in d1.values():
        nD1 = c.amax(nD1, v)
    actD1 = max(d1, key=lambda k: float(c.exact_rat(d1[k].upper())))
    out["n0_D1"] = {"q1": q1, "t1": t1, "x_star": xs, "interval": S(nD1), "rational_upper": str(c.dec_up(nD1, 6)),
                    "active_entry": actD1, "argmax_logq_t": pt, "box_iterations": it,
                    "nonfinite_forced_splits": c.NONFINITE[0] - nf0,
                    "entries": {k: S(v) for k, v in d1.items()},
                    "lower_limit_5_over_7pi_plus_0.22737": S(ll),
                    "definition": "sup_{q>=3,t>=0} [N^{+,+1}_q(t) - t/pi log(q(t+e))]^+ / log(q(t+e))",
                    "reduction": "Lemma G'(2) ispati adim 1 (kutu, yalniz D1), adim 2 (tau_I), adim 4 (tau_II)",
                    "direction": "ust"}
    log("n0_D1: " + json.dumps(out["n0_D1"]))

    # (iii) n0^zeta
    t1z = arb(fmpq(args.zeta_t1))

    def rz(t):
        G = (t + c.E).log()
        return c.pos(2 * c.Nzeta(t) / G - t / c.PI)

    z_lo, z_ub = c.sup_1d(rz, arb(0), t1z, tol)
    Rz = -t1z / c.PI * c.LOG2PIE + 2 * c.B_C1 * t1z.log() + 2 * c.B_C2 * t1z.log().log() + 2 * c.B_C3
    tail = c.pos(Rz)
    nz = c.amax(arb.union(z_lo, z_ub), tail)
    out["n0_zeta"] = {"t1": args.zeta_t1, "interval": S(nz), "rational_upper": str(c.dec_up(nz, 6)),
                      "entries": {"sup_0_t1": S(arb.union(z_lo, z_ub)), "tail_R_zeta_t1_plus": S(tail)},
                      "value_at_t0": S(rz(arb(0))),
                      "definition": "sup_{t>=0} [2N^+_zeta(t) - t/pi log(t+e)]^+ / log(t+e); t<e: N^+_zeta(t) = N^+_zeta(e)",
                      "reduction": "[0,t1] titiz 1-boyutlu sup; t>t1: (F3) pay <= R_zeta(t1)^+ (R_zeta azalan), payda >= 1",
                      "direction": "ust"}
    log("n0_zeta: " + json.dumps(out["n0_zeta"]))
    with open(os.path.join(args.out, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    c.progress("bitti", 1, 1, status="bitti")
    log(f"bitti {datetime.now().isoformat()} toplam {time.time()-c.T_START:.1f}s")


if __name__ == "__main__":
    main()
