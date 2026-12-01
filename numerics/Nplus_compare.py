"""
Nplus_update: compare metrics.json of runs made with the Version 1.4 N+_q (no "ell <= 1.567 -> 0" branch) against the
reference runs made with the old N+_q.  Pure JSON comparison (no numerics): every leaf is compared as text; differing
leaves are listed.  Key quantities (C, n0, a0-natural, a1, K+_*) are extracted and compared explicitly.

Run (project root):
  <venv>/python -B code/numerics/Nplus_compare.py --out results/Nplus_update/<stamp> --pairs <name>=<old>:<new> ...
Deterministic; --seed is recorded only.
"""
import argparse
import json
import os

ap = argparse.ArgumentParser()
ap.add_argument("--out", required=True)
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--pairs", nargs="+", required=True, help="name=old_metrics.json:new_metrics.json")
args = ap.parse_args()

# leaves that legitimately differ between two runs (time stamps, output paths, timings): ignored in the
# "substantive" list but still reported separately
IGN_LAST_SUBSTR = ("time", "elapsed", "seconds", "stamp", "duration")
IGN_LAST_EXACT = {"out", "progress", "outdir", "run", "wrote"}
IGN_FIRST = {"run", "meta"}

KEYS = {
    "official": {
        "C_interval": ["result", "C_interval"],
        "C_rational_upper": ["result", "C_rational_upper"],
        "n0_D1_used": ["n0", "n0_D1_used"],
        "n0_zeta_used": ["n0", "n0_zeta_used"],
        "n0_D1_interval": ["n0", "n0_D1_interval"],
        "n0_D1_argmax_logq_t": ["n0", "n0_D1_argmax_logq_t"],
        "a0_natural": ["lemma_U", "A6sharp", "a0_natural"],
        "a1": ["lemma_U", "a1"],
        "K_plus_star": ["result", "K_plus_star"],
        "selected_parameters": ["result", "selected_parameters"],
        "all_conditions_ok": ["result", "all_conditions_ok"],
    },
    "recheck_A6sharp": {
        "C_upper": ["rigorous_upper_bound_C"],
        "C": ["metrics", "C"],
        "n0_D1": ["metrics", "n0_D1"],
        "n0K_D1_upper": ["metrics", "n0K_D1_upper"],
        "n0_zeta": ["metrics", "n0_zeta"],
        "a0": ["metrics", "a0"],
        "a1": ["metrics", "a1"],
        "K_plus_star": ["metrics", "K_plus_star"],
        "n0K_D1_argmax_logq_t": ["extra", "n0K_D1_argmax_logq_t"],
        "n0K_bb_iterations": ["extra", "n0K_bb_iterations"],
    },
    "C_recheck": {
        "C_upper": ["rigorous_upper_bound_C"],
        "C": ["metrics", "C"],
        "n0_D1": ["metrics", "n0_D1"],
        "n0K_D1_upper": ["metrics", "n0K_D1_upper"],
        "n0_zeta": ["metrics", "n0_zeta"],
        "a0": ["metrics", "a0"],
        "a1": ["metrics", "a1"],
        "n0K_D1_argmax_logq_t": ["extra", "n0K_D1_argmax_logq_t"],
        "n0K_bb_iterations": ["extra", "n0K_bb_iterations"],
    },
    "C_isolated": {
        "C_upper_primary": ["C_upper_primary"],
        "table_n0": ["runs", "table_n0"],
        "computed_n0": ["runs", "computed_n0"],
    },
}


def leaves(x, path=()):
    if isinstance(x, dict):
        for k, v in x.items():
            yield from leaves(v, path + (str(k),))
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from leaves(v, path + (str(i),))
    else:
        yield path, x


def get(d, p):
    for k in p:
        if not isinstance(d, dict) or k not in d:
            return "<yok>"
        d = d[k]
    return d


def ignorable(path):
    last = path[-1].lower() if path else ""
    return (path and path[0] in IGN_FIRST) or last in IGN_LAST_EXACT or any(t in last for t in IGN_LAST_SUBSTR)


report = {"seed": args.seed, "pairs": {}}
lines = []
for spec in args.pairs:
    name, rest = spec.split("=", 1)
    old_p, new_p = rest.split(":", 1) if rest.count(":") == 1 else rest.rsplit(":", 1)
    old = json.load(open(old_p, encoding="utf-8"))
    new = json.load(open(new_p, encoding="utf-8"))
    lo = dict(leaves(old))
    ln = dict(leaves(new))
    diff, diff_ign = [], []
    for k in sorted(set(lo) | set(ln)):
        a, b = lo.get(k, "<yok>"), ln.get(k, "<yok>")
        if json.dumps(a, ensure_ascii=False) != json.dumps(b, ensure_ascii=False):
            (diff_ign if ignorable(k) else diff).append({"path": "/".join(k), "old": a, "new": b})
    keyvals = {}
    kdef = KEYS.get(name.split("#")[0], {})
    for kn, kp in kdef.items():
        a, b = get(old, kp), get(new, kp)
        keyvals[kn] = {"old": a, "new": b,
                       "identical": json.dumps(a, ensure_ascii=False) == json.dumps(b, ensure_ascii=False)}
    report["pairs"][name] = {"old": old_p, "new": new_p, "n_leaves_old": len(lo), "n_leaves_new": len(ln),
                             "n_diff_substantive": len(diff), "n_diff_ignored_timing_path": len(diff_ign),
                             "diff_substantive": diff, "diff_ignored_timing_path": diff_ign,
                             "key_values": keyvals,
                             "key_values_all_identical": all(v["identical"] for v in keyvals.values())}
    lines.append(f"[{name}] leaves old={len(lo)} new={len(ln)} substantive diffs={len(diff)} "
                 f"ignored(timing/path)={len(diff_ign)} key_values_all_identical="
                 f"{report['pairs'][name]['key_values_all_identical']}")
    for kn, v in keyvals.items():
        lines.append(f"   {kn}: identical={v['identical']} old={json.dumps(v['old'], ensure_ascii=False)[:200]} "
                     f"new={json.dumps(v['new'], ensure_ascii=False)[:200]}")
    for d in diff[:200]:
        lines.append(f"   DIFF {d['path']}: old={json.dumps(d['old'], ensure_ascii=False)[:160]} "
                     f"new={json.dumps(d['new'], ensure_ascii=False)[:160]}")

os.makedirs(args.out, exist_ok=True)
with open(os.path.join(args.out, "compare.json"), "w", encoding="utf-8") as f:
    json.dump(report, f, indent=1, ensure_ascii=False)
print("\n".join(lines))
