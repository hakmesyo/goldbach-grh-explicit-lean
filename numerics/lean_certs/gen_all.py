"""Faz 5 adim 2a: tum Lean sertifika dosyalarini uretir (Euler carpimlari, K+_* zinciri, a1 sertifikasi).

Calistirma (proje kokunden):
    <data>/venv/Scripts/python.exe -B code/numerics/lean_certs/gen_all.py --out <kosu klasoru> [--only euler]
        [--params 1.3] [--lean-dir <dizin>]
Deterministiktir; --seed yalniz kayit icindir. Yazilan Lean dosyalari: <lean-dir>/<Ad>.lean (varsayilan
code/lean/Goldbach/Cert). --params: parametre surumu (params.py; varsayilan gecerli surum 1.3).
Kosu klasorune generated_files.json (dosya adi, sha256, boyut) ve bounds.json (uretilen rasyonel sinirlar) yazilir.
"""
import argparse
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
CERT = os.path.join(ROOT, "code", "lean", "Goldbach", "Cert")


def write(name, text, rec, d=None):
    p = os.path.join(d or CERT, name)
    with open(p, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    b = text.encode("utf-8")
    rec[name] = {"sha256": hashlib.sha256(b).hexdigest(), "bytes": len(b)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--only", default="all")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--params", default="1.3")
    ap.add_argument("--lean-dir", default=CERT)
    a = ap.parse_args()
    import params
    params.use(a.params)
    os.makedirs(a.lean_dir, exist_ok=True)
    os.makedirs(a.out, exist_ok=True)
    rec, bounds = {}, {}
    import gen_euler as ge
    pr, pairs, chunks, res, l9999 = ge.build()
    if a.only in ("all", "euler"):
        write("Primes10k.lean", ge.lean_primes(pr, chunks), rec, a.lean_dir)
        write("EulerProducts.lean", ge.lean_euler(chunks, res, l9999), rec, a.lean_dir)
    for k, v in res.items():
        bounds[k] = {"final": str(v["final"]), "final_float": float(v["final"]),
                     "direction": "lower" if k == "C2m" else "upper",
                     "exact_product_of_rational_factors": float(v["exact_prod_g"])}
    if a.only in ("all", "sharp"):
        import gen_sharp as gs
        out = gs.generate(res, a.out)
        for name, text in out["files"].items():
            write(name, text, rec, a.lean_dir)
        bounds.update(out["bounds"])
        import check_sharp as cs
        chk = cs.run(out, res)
        with open(os.path.join(a.out, "check.json"), "w", encoding="utf-8") as f:
            json.dump(chk, f, indent=1, ensure_ascii=False)
        if not chk["transcription_ok"]:
            raise SystemExit("transkripsiyon kontrolu BASARISIZ")
    with open(os.path.join(a.out, "generated_files.json"), "w", encoding="utf-8") as f:
        json.dump(rec, f, indent=1)
    with open(os.path.join(a.out, "bounds.json"), "w", encoding="utf-8") as f:
        json.dump(bounds, f, indent=1, ensure_ascii=False)
    print(json.dumps(rec, indent=1))


if __name__ == "__main__":
    main()
