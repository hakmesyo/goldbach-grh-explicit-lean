"""Phase 5 M8b metrics (results/faz5_M8b/<STAMP>/prereg.md).

Usage: python -B code/scripts/m8b_util.py <run> <seed> <k1> <k2> <loop_rc> <loop_seconds> <total_seconds>
Reads calls.txt, stdout_all.txt, stderr_all.txt, module_list.txt, sources_sha256_{start,end}.txt,
build_sha256_{start,end}.txt, newer_files.txt, peak_memory.csv.summary.json; writes metrics.json.
Exit 0 iff every criterion of this run is true.
"""
import hashlib
import json
import os
import re
import sys


def read(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read()


def hashes(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


def blocks(p):
    """'### k=K M ...' headed blocks -> {K: (header, [lines])}"""
    out, cur = {}, None
    for line in read(p).splitlines():
        m = re.match(r"^### k=(\d+) (\S+) (.*)$", line)
        if m:
            cur = int(m.group(1))
            out[cur] = (line, [])
        elif cur is not None:
            out[cur][1].append(line)
    return out


def main():
    run, seed, k1, k2, loop_rc, loop_s, total_s = sys.argv[1:8]
    k1, k2 = int(k1), int(k2)
    mods = read(os.path.join(run, "module_list.txt")).split()
    calls = []
    for line in read(os.path.join(run, "calls.txt")).splitlines():
        k, m, r, e, nerr = line.split()
        calls.append({"k": int(k), "module": m, "exit": int(r), "seconds": int(e), "stderr_bytes": int(nerr)})
    so, se = blocks(os.path.join(run, "stdout_all.txt")), blocks(os.path.join(run, "stderr_all.txt"))
    per, problems = {}, []
    for c in calls:
        k, m = c["k"], c["module"]
        out = [x for x in so.get(k, ("", []))[1] if x.strip()]
        err = [x for x in se.get(k, ("", []))[1] if x.strip()]
        if m == "Goldbach":
            stdout_ok = (len(out) == 3 and out[0].startswith("replaying Goldbach ") and out[1].startswith("M8B_ROOT ")
                         and out[2] == "M8B_ROOT_OK Goldbach")
        else:
            stdout_ok = out == ["replaying " + m]
        bad = [x for x in out + err if re.search(r"error|problem|exception|panic|sorry|PANIC", x, re.I)]
        ok = c["exit"] == 0 and c["stderr_bytes"] == 0 and not err and stdout_ok and not bad
        per[m] = dict(c, stdout=out, stderr=err, stdout_ok=stdout_ok, passed=ok)
        if not ok:
            problems.append({"module": m, "k": k, "exit": c["exit"], "stdout": out, "stderr": err})
    expected = mods[k1 - 1:k2]
    checked = [c["module"] for c in calls]
    root_line = next((x for x in per.get("Goldbach", {}).get("stdout", []) if x.startswith("M8B_ROOT ")), None)
    s0, s1 = hashes(os.path.join(run, "sources_sha256_start.txt")), hashes(os.path.join(run, "sources_sha256_end.txt"))
    b0, b1 = hashes(os.path.join(run, "build_sha256_start.txt")), hashes(os.path.join(run, "build_sha256_end.txt"))
    golean = sorted(p for p in b0 if re.search(r"lib/lean/Goldbach.*\.olean$", p))
    newer = read(os.path.join(run, "newer_files.txt"))
    pk = int(re.search(r"packages_newer_files: (\d+)", newer).group(1))
    bn = int(re.search(r"build_newer_entries: (\d+)", newer).group(1))
    mem = None
    mp = os.path.join(run, "peak_memory.csv.summary.json")
    if os.path.exists(mp):
        mem = json.loads(read(mp).lstrip("﻿"))
    secs = [c["seconds"] for c in calls]
    psha = hashlib.sha256(open(os.path.join(run, "prereg.md"), "rb").read()).hexdigest()
    crit = {
        "a_all_expected_checked": checked == expected,
        "b_all_passed": len(problems) == 0 and len(calls) > 0,
        "c_final_montage_named": all(n in per and per[n]["passed"] for n in ("Goldbach.Final", "Goldbach.Analytic.Montage")
                                     if n in expected),
        "d_sources_unchanged": s0 == s1 and len(s0) > 0,
        "e_build_unchanged": b0 == b1 and len(b0) > 0 and bn == 0,
        "f_packages_untouched": pk == 0,
        "g_loop_rc0": int(loop_rc) == 0,
    }
    met = {
        "experiment": os.path.basename(os.path.dirname(run.rstrip("/\\"))),
        "run_dir": run,
        "seed": int(seed),
        "range": [k1, k2],
        "n_modules_total_list": len(mods),
        "n_expected_this_run": len(expected),
        "n_checked": len(calls),
        "n_passed": sum(1 for v in per.values() if v["passed"]),
        "problems": problems,
        "named": {n: ({"k": per[n]["k"], "exit": per[n]["exit"], "seconds": per[n]["seconds"],
                       "stdout": per[n]["stdout"], "passed": per[n]["passed"]} if n in per else "not checked in this run")
                  for n in ("Goldbach.Final", "Goldbach.Analytic.Montage", "Goldbach")},
        "root_replay_line": root_line,
        "loop_rc": int(loop_rc),
        "loop_seconds": int(loop_s),
        "total_seconds": int(total_s),
        "seconds_sum_per_module": sum(secs),
        "seconds_min_max_mean": [min(secs), max(secs), round(sum(secs) / len(secs), 1)] if secs else None,
        "per_module": {m: {"k": v["k"], "exit": v["exit"], "seconds": v["seconds"], "stderr_bytes": v["stderr_bytes"],
                           "passed": v["passed"]} for m, v in per.items()},
        "hashes": {
            "n_source_files": len(s0), "sources_start_eq_end": s0 == s1,
            "sources_changed": sorted(k for k in set(s0) | set(s1) if s0.get(k) != s1.get(k)),
            "n_build_files": len(b0), "build_start_eq_end": b0 == b1,
            "build_changed": sorted(k for k in set(b0) | set(b1) if b0.get(k) != b1.get(k))[:50],
            "n_goldbach_olean": len(golean),
            "goldbach_olean_start_eq_end": all(b0.get(p) == b1.get(p) for p in golean),
            "build_sha256_start_file_sha256": hashlib.sha256(open(os.path.join(run, "build_sha256_start.txt"), "rb").read()).hexdigest(),
            "build_newer_entries": bn, "packages_newer_files": pk,
        },
        "peak_memory_mb": mem,
        "prereg_sha256": psha,
        "criteria": crit,
        "all_criteria_this_run": all(crit.values()),
        "complete_129": all(crit.values()) and k1 == 1 and k2 == len(mods),
    }
    with open(os.path.join(run, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(met, f, indent=1, ensure_ascii=False)
    print(json.dumps({"criteria": crit, "n_checked": len(calls), "n_passed": met["n_passed"],
                      "loop_seconds": int(loop_s)}, ensure_ascii=False))
    sys.exit(0 if all(crit.values()) else 1)


if __name__ == "__main__":
    main()
