"""Lean v8.1 anlik goruntusunun dondurulmasi (Lean kaynaklarina ve .olean'lara YALNIZ OKUMA; derleme YOK).

Yapilanlar:
  1. code/lean altindaki kaynaklar (*.lean, lakefile.toml, lake-manifest.json, lean-toolchain; .lake HARIC) icin
     sha256 manifesti (bicim: "<sha256> *code/lean/<yol>", M8b/M8c sources listeleriyle ayni bicim).
  2. .lake/build altindaki BUTUN dosyalar icin sha256 manifesti (bicim: "<sha256> *./<yol>", M8b/M8c
     build_sha256_end.txt ile ayni bicim; .lake/build dizininden goreli) ve ayrica yalniz proje .olean listesi.
  3. Bu listeler M8b, M8c ve M8c-mini build_sha256_end.txt dosyalariyla yol bazinda (sha256 = bayt esitligi)
     karsilastirilir.
  4. Kaynak arsivi (tar.gz) buyuk dosya yoluna yazilir: <data>/frozen/lean_v8_1/;
     arsiv yeniden acilip her uye manifestle karsilastirilir.
  5. Kayit results/freeze_lean_v8_1/<damga>/ altina yazilir.

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/scripts/freeze_lean_v8_1.py --seed 0
Deterministik; --seed yalniz kayit icindir.
"""
import argparse
import hashlib
import io
import json
import os
import platform
import sys
import tarfile
import time
from datetime import datetime

HERE = os.path.abspath(__file__)
ROOT = os.path.abspath(os.path.join(os.path.dirname(HERE), "..", ".."))
LEAN = os.path.join(ROOT, "code", "lean")
BUILD = os.path.join(LEAN, ".lake", "build")
BIG = "<data>"
REFS = {
    "M8b": os.path.join(ROOT, "results", "faz5_M8b", "20261129-213746", "build_sha256_end.txt"),
    "M8c": os.path.join(ROOT, "results", "faz5_M8c", "20261129-234328", "build_sha256_end.txt"),
    "M8c_mini": os.path.join(ROOT, "results", "faz5_M8c_mini", "20261130-125444", "build_sha256_end.txt"),
}
SRC_REF = os.path.join(ROOT, "results", "faz5_M8c_mini", "20261130-125444", "sources_sha256_end.txt")
M8B_LIST_SHA = "869df27a5da7a86d0a244210020b026b07902d51e91fe669c13f3b59fc52c39a"

ap = argparse.ArgumentParser()
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--stamp", default=None)
args = ap.parse_args()
STAMP = args.stamp or datetime.now().strftime("%Y%m%d-%H%M%S")
OUT = os.path.join(ROOT, "results", "freeze_lean_v8_1", STAMP)
FROZ = os.path.join(BIG, "frozen", "lean_v8_1")
os.makedirs(OUT, exist_ok=False)
os.makedirs(FROZ, exist_ok=True)
PROG = os.path.join(ROOT, "results", "_progress", "freeze_lean_v8_1.txt")
T0 = time.time()
START = datetime.now()
LOGF = open(os.path.join(OUT, "log.txt"), "a", encoding="utf-8")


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
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: freeze_lean_v8_1\nkosu klasoru: results/freeze_lean_v8_1/{STAMP}\nasama: {stage}\n"
                f"biten/toplam: {done}/{total} ({100 * frac:.1f}%)\nbaslangic: {START:%Y-%m-%d %H:%M:%S}\n"
                f"son guncelleme: {now:%Y-%m-%d %H:%M:%S}\nTAHMIN bitis: {eta}\ndurum: {status}\n")


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def read_list(p):
    d = {}
    for line in open(p, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line or line.startswith("---"):
            continue
        h, _, path = line.partition(" *")
        d[path] = h
    return d


def compare(cur, ref, pred=lambda p: True):
    c = {p: h for p, h in cur.items() if pred(p)}
    r = {p: h for p, h in ref.items() if pred(p)}
    common = sorted(set(c) & set(r))
    equal = [p for p in common if c[p] == r[p]]
    differ = [p for p in common if c[p] != r[p]]
    return {"n_current": len(c), "n_reference": len(r), "n_common": len(common), "n_equal": len(equal),
            "differ": differ, "only_in_current": sorted(set(c) - set(r)), "only_in_reference": sorted(set(r) - set(c)),
            "identical_sets": (not differ) and set(c) == set(r)}


def main():
    progress("baslangic", 0, 6)
    with open(os.path.join(OUT, "command.txt"), "w", encoding="utf-8") as f:
        f.write(f"cwd: {os.getcwd()}\n{sys.executable} -B {' '.join(sys.argv)}\n")
    with open(os.path.join(OUT, "seeds.txt"), "w", encoding="utf-8") as f:
        f.write(f"seed={args.seed} (deterministik; rastgele sayi kullanilmaz)\n")
    # ---- 1) kaynaklar
    src = []
    for dp, dns, fns in os.walk(LEAN):
        dns[:] = sorted(d for d in dns if d != ".lake")
        for fn in sorted(fns):
            rel = os.path.relpath(os.path.join(dp, fn), ROOT).replace(os.sep, "/")
            if fn.endswith(".lean") or fn in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                src.append(rel)
    src.sort()
    src_sha = {p: sha_file(os.path.join(ROOT, p)) for p in src}
    src_txt = "".join(f"{src_sha[p]} *{p}\n" for p in src)
    with open(os.path.join(OUT, "sources_sha256.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(src_txt)
    n_lean = sum(1 for p in src if p.endswith(".lean"))
    log(f"kaynak: {len(src)} dosya ({n_lean} .lean); manifest sha256 {sha_bytes(src_txt.encode())}")
    ref_src = {p: h for p, h in read_list(SRC_REF).items() if p.startswith("code/lean/")}
    src_cmp = compare(src_sha, ref_src)
    log(f"kaynak karsilastirma (M8c-mini sources_sha256_end, code/lean/ kismi): esit {src_cmp['n_equal']}/"
        f"{src_cmp['n_common']}, farkli {src_cmp['differ']}, yalniz simdi {len(src_cmp['only_in_current'])}, "
        f"yalniz referans {src_cmp['only_in_reference']}")
    progress("build manifesti", 1, 6)
    # ---- 2) build
    blist = []
    newest = (0.0, None)
    for dp, dns, fns in os.walk(BUILD):
        dns.sort()
        for fn in sorted(fns):
            ap_ = os.path.join(dp, fn)
            rel = "./" + os.path.relpath(ap_, BUILD).replace(os.sep, "/")
            blist.append((rel, ap_))
            mt = os.path.getmtime(ap_)
            if mt > newest[0]:
                newest = (mt, rel)
    blist.sort()
    bsha = {}
    for i, (rel, ap_) in enumerate(blist):
        bsha[rel] = sha_file(ap_)
        if i % 200 == 0:
            progress("build manifesti", 1 + i / max(len(blist), 1), 6)
    b_txt = "".join(f"{bsha[r]} *{r}\n" for r, _ in blist)
    with open(os.path.join(OUT, "build_sha256.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(b_txt)
    is_olean = lambda p: p.endswith(".olean")
    o_txt = "".join(f"{bsha[r]} *{r}\n" for r, _ in blist if is_olean(r))
    with open(os.path.join(OUT, "olean_sha256.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write(o_txt)
    b_list_sha = sha_bytes(b_txt.encode())
    log(f"build: {len(blist)} dosya, {sum(1 for r in bsha if is_olean(r))} .olean; liste sha256 {b_list_sha}; "
        f"en yeni dosya {newest[1]} ({datetime.fromtimestamp(newest[0]):%Y-%m-%d %H:%M:%S})")
    progress("karsilastirma", 3, 6)
    # ---- 3) karsilastirma
    cmpres = {}
    for name, p in REFS.items():
        ref = read_list(p)
        cmpres[name] = {"reference_file": os.path.relpath(p, ROOT).replace(os.sep, "/"),
                        "reference_file_sha256": sha_file(p),
                        "olean": compare(bsha, ref, is_olean),
                        "all_build_files": compare(bsha, ref)}
        o, a = cmpres[name]["olean"], cmpres[name]["all_build_files"]
        log(f"[{name}] .olean: esit {o['n_equal']}/{o['n_common']} ortak; farkli {o['differ']}; yalniz simdi "
            f"{o['only_in_current']}; yalniz ref {o['only_in_reference']} | tum build: esit {a['n_equal']}/"
            f"{a['n_common']}, farkli {len(a['differ'])}, yalniz simdi {len(a['only_in_current'])}, yalniz ref "
            f"{len(a['only_in_reference'])}; ayni kume: {a['identical_sets']}")
    m8b_ok = cmpres["M8b"]["reference_file_sha256"] == M8B_LIST_SHA
    log(f"M8b referans liste sha256 = {cmpres['M8b']['reference_file_sha256']} (beklenen 869df27a...: {m8b_ok})")
    progress("arsiv", 4, 6)
    # ---- 4) arsiv
    arc = os.path.join(FROZ, f"lean_v8_1_src_{STAMP}.tar.gz")
    with tarfile.open(arc, "w:gz") as tf:
        for p in src:
            tf.add(os.path.join(ROOT, p), arcname=p, recursive=False)
    arc_sha = sha_file(arc)
    arc_size = os.path.getsize(arc)
    # dogrulama: yeniden ac, uyeleri hashle
    bad, seen = [], set()
    with tarfile.open(arc, "r:gz") as tf:
        for m in tf.getmembers():
            if not m.isfile():
                continue
            data = tf.extractfile(m).read()
            seen.add(m.name)
            if src_sha.get(m.name) != sha_bytes(data):
                bad.append(m.name)
    arc_ok = (not bad) and seen == set(src)
    with open(os.path.join(OUT, "big_files.txt"), "w", encoding="utf-8") as f:
        f.write(f"{arc}\t{arc_size}\t{arc_sha}\n")
    with open(os.path.join(FROZ, f"lean_v8_1_src_{STAMP}.sha256"), "w", encoding="utf-8", newline="\n") as f:
        f.write(f"{arc_sha} *lean_v8_1_src_{STAMP}.tar.gz\n")
    log(f"arsiv {arc} boyut {arc_size} sha256 {arc_sha}; uyeler {len(seen)}; dogrulama {arc_ok} (hatali {bad})")
    progress("kayit", 5, 6)
    # ---- 5) env + metrics
    with open(os.path.join(OUT, "env.txt"), "w", encoding="utf-8") as f:
        f.write(f"python {sys.version}\nplatform {platform.platform()}\nprocessor {platform.processor()}\n"
                f"sha256 {HERE} {sha_file(HERE)}\n"
                f"lean-toolchain: {open(os.path.join(LEAN, 'lean-toolchain'), encoding='utf-8').read().strip()}\n"
                f".lake -> {os.path.realpath(os.path.join(LEAN, '.lake'))}\n"
                f"not: Lean derlemesi YAPILMADI; Lean kaynaklari ve .olean'lar yalniz okundu.\n")
    M = {"label": "Lean v8.1 dondurma (yalniz okuma; derleme yok)",
         "stamp": STAMP,
         "sources": {"n_files": len(src), "n_lean": n_lean, "manifest": "sources_sha256.txt",
                     "manifest_sha256": sha_bytes(src_txt.encode()),
                     "vs_M8c_mini_sources_end": {k: src_cmp[k] for k in
                                                 ("n_equal", "n_common", "differ", "only_in_current",
                                                  "only_in_reference")},
                     "identical_to_M8c_mini_end": src_cmp["identical_sets"]},
         "build": {"n_files": len(blist), "n_olean": sum(1 for r in bsha if is_olean(r)),
                   "manifest": "build_sha256.txt", "manifest_sha256": b_list_sha,
                   "olean_manifest": "olean_sha256.txt", "olean_manifest_sha256": sha_bytes(o_txt.encode()),
                   "newest_file": newest[1],
                   "newest_mtime": datetime.fromtimestamp(newest[0]).strftime("%Y-%m-%d %H:%M:%S")},
         "compare": cmpres,
         "M8b_reference_list_sha256_matches_869df27a": m8b_ok,
         "olean_identical_to_M8b_on_common_paths": not cmpres["M8b"]["olean"]["differ"],
         "olean_identical_to_M8c": cmpres["M8c"]["olean"]["identical_sets"],
         "olean_identical_to_M8c_mini": cmpres["M8c_mini"]["olean"]["identical_sets"],
         "build_identical_to_M8c_mini": cmpres["M8c_mini"]["all_build_files"]["identical_sets"],
         "archive": {"path": arc, "size_bytes": arc_size, "sha256": arc_sha, "n_members": len(seen),
                     "roundtrip_ok": arc_ok, "bad_members": bad},
         "seconds": round(time.time() - T0, 1)}
    with open(os.path.join(OUT, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M, f, indent=1, ensure_ascii=False)
    progress("bitti", 6, 6, status="bitti")
    log(f"bitti; {OUT}")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:  # kayit: basarisiz + neden
        progress("hata", 0, 6, status=f"basarisiz: {type(e).__name__}: {e}")
        log(f"BASARISIZ: {type(e).__name__}: {e}")
        raise
