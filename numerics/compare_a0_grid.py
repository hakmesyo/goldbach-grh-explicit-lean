"""a0 (yeni) <= a0 (eski) kontrolu: iki grid.csv'nin ortak (asama, lam, kap, N_*) noktalarinda a0_upper karsilastirmasi.
Kullanim: python -B code/numerics/compare_a0_grid.py <eski grid.csv> <yeni grid.csv> <cikti json>"""
import csv
import json
import sys


def load(p):
    d = {}
    for r in csv.DictReader(open(p, encoding="utf-8")):
        if r["a0_upper"]:
            d[(r["stage"], r["lam"], r["kap"], r["N_star"])] = float(r["a0_upper"])
    return d


o, n = load(sys.argv[1]), load(sys.argv[2])
common = [k for k in n if k in o]
bad = [list(k) for k in common if n[k] > o[k]]
diff = [o[k] - n[k] for k in common]
out = {"old": sys.argv[1], "new": sys.argv[2], "n_new_points_with_a0": len(n), "n_common": len(common),
       "n_new_gt_old": len(bad), "examples_new_gt_old": bad[:10], "min_old_minus_new": min(diff),
       "max_old_minus_new": max(diff), "note": "float (a0_upper sutunu, 12+ basamak); tani"}
json.dump(out, open(sys.argv[3], "w", encoding="utf-8"), indent=2)
print(json.dumps(out))
