"""Phase 5 M8c follow-up (<internal> 20261130-0930 T5): list the Mathlib .olean files of the M8c provenance TSV whose
mtime lies OUTSIDE the cache-download window used in M8c (ltar mtime min - 60 s .. ltar mtime max + 600 s).

Usage: python -B code/scripts/m8c_prov_outside.py <packages_olean_sha256.tsv> <provenance_summary.json> <out_dir>
Reads only recorded M8c files (no file system scan). The TSV stores mtimes truncated to whole seconds and the
summary stores the ltar window ends truncated to whole seconds; rows whose second lies within 1 s of a window
boundary are flagged as "boundary" (classification there is not decidable from the recorded data).
Writes outside_window.tsv and metrics.json into <out_dir>; exit 0.
"""
import datetime as dt
import hashlib
import json
import os
import sys

FMT = "%Y-%m-%d %H:%M:%S"


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def main():
    tsv, summ_p, outd = sys.argv[1:4]
    os.makedirs(outd, exist_ok=True)
    with open(summ_p, encoding="utf-8") as f:
        summ = json.load(f)
    ev = summ["cache_evidence"]
    lo = dt.datetime.strptime(ev["ltar_mtime_min"], FMT) - dt.timedelta(seconds=60)
    hi = dt.datetime.strptime(ev["ltar_mtime_max"], FMT) + dt.timedelta(seconds=600)
    rows, header = [], None
    with open(tsv, encoding="utf-8") as f:
        for i, line in enumerate(f):
            parts = line.rstrip("\n").split("\t")
            if i == 0:
                header = parts
                continue
            rows.append(parts)
    math = [r for r in rows if r[0] == "mathlib"]
    outside, boundary = [], []
    for r in math:
        t = dt.datetime.strptime(r[3], FMT)
        if abs((t - lo).total_seconds()) <= 1 or abs((t - hi).total_seconds()) <= 1:
            boundary.append(r)
        if t < lo or t > hi + dt.timedelta(seconds=1) - dt.timedelta(microseconds=1):
            outside.append(r)
    outside.sort(key=lambda r: (r[3], r[1]))
    out_tsv = os.path.join(outd, "outside_window.tsv")
    with open(out_tsv, "w", encoding="utf-8", newline="\n") as f:
        f.write("\t".join(header) + "\tside\n")
        for r in outside:
            side = "before" if dt.datetime.strptime(r[3], FMT) < lo else "after"
            f.write("\t".join(r) + "\t" + side + "\n")
    m = {
        "input_tsv": tsv, "input_tsv_sha256": sha_file(tsv),
        "input_summary": summ_p, "input_summary_sha256": sha_file(summ_p),
        "window_lo": lo.strftime(FMT), "window_hi": hi.strftime(FMT),
        "n_mathlib_olean": len(math), "n_outside": len(outside),
        "n_inside": len(math) - len(outside),
        "m8c_reported_inside": ev.get("n_mathlib_olean_mtime_in_ltar_window_minus60s_plus600s"),
        "consistent_with_m8c": (len(math) - len(outside)) == ev.get(
            "n_mathlib_olean_mtime_in_ltar_window_minus60s_plus600s"),
        "n_boundary_rows": len(boundary),
        "outside_mtime_min": outside[0][3] if outside else None,
        "outside_mtime_max": outside[-1][3] if outside else None,
        "outside_before": sum(1 for r in outside if dt.datetime.strptime(r[3], FMT) < lo),
        "outside_after": sum(1 for r in outside if dt.datetime.strptime(r[3], FMT) >= lo),
        "outside_relpaths": [r[1] for r in outside],
        "out_tsv": out_tsv, "out_tsv_sha256": sha_file(out_tsv),
    }
    with open(os.path.join(outd, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(m, f, indent=1)
    print("M8C_PROV_OUTSIDE n_mathlib=%d outside=%d consistent=%s boundary=%d" % (
        len(math), len(outside), m["consistent_with_m8c"], len(boundary)))


if __name__ == "__main__":
    main()
