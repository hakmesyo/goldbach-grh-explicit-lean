"""Helpers for faz5_M8a (clean, cache-less, sequential build; results/faz5_M8a/<STAMP>/prereg.md).

  python -B m8a_util.py topo <lean_dir> <out_order> <out_outside>
      import closure S of Goldbach.lean (Goldbach.* modules) and the build order of prereg section 2:
      non-Axioms modules topologically (Kahn, ties by name), then *Axioms* modules topologically with
      Goldbach.Analytic.M7eAxioms last if possible; the root `Goldbach` is NOT listed (built by the final
      bare `lake build`). <out_outside>: Goldbach/**/*.lean files outside the closure (information).
  python -B m8a_util.py filterlog <full_log> <out_log> <order_file>
      the results/ copy of the build log: `==` markers, every status line of a Goldbach module or of a
      non-Goldbach "Built" job, `Build completed`, error / sorry lines, and the complete own block
      (messages printed under the status line) of every "Built <Goldbach module>" job.
  python -B m8a_util.py metrics <run_dir> <full_log> <m8pre_run> <lean_dir> <order_file> <seed> <build_s> <total_s> <calls_file>
      prereg criteria (a)-(k) -> <run_dir>/metrics.json (exit 0 iff all_success_criteria).
  python -B m8a_util.py dry <m8pre_build_log> <order_file> <out_json>
      dry run of the log parser on the M8pre (incremental) log (prereg section 5).
Deterministic; no randomness.
"""
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m8pre_util import strip_lean_comments, FORBIDDEN, STD  # noqa: E402  (read-only reuse)

STATUS = re.compile(r"^(\S+) \[(\d+)/(\d+)\] (\w+) (\S+)(.*)$")
MARK = re.compile(r"^== ")
AX_ENTRY = re.compile(r"(info: \S+ '\S+?' depends on axioms: \[[^\]]*\])|(info: \S+ '\S+?' does not depend on any axioms)",
                      re.S)
M7E = "Goldbach.Analytic.M7eAxioms"
FINALS = ["Goldbach.Final.final_theoremA", "Goldbach.Final.final_corollaryC"]


def sha_file(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def read(p, default=None):
    if not os.path.exists(p):
        return default
    return open(p, encoding="utf-8", errors="replace").read()


def is_axioms(mod):
    return "Axioms" in mod.split(".")[-1]


def mod_path(lean, mod):
    return os.path.join(lean, *mod.split(".")) + ".lean"


def imports_of(path):
    out = []
    for line in open(path, encoding="utf-8", errors="replace"):
        s = line.strip()
        if s.startswith("import "):
            out.append(s.split()[1])
    return out


def closure(lean):
    seen, stack, deps = set(), [m for m in imports_of(os.path.join(lean, "Goldbach.lean")) if m.startswith("Goldbach.")], {}
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        deps[m] = [d for d in imports_of(mod_path(lean, m)) if d.startswith("Goldbach.")]
        stack.extend(deps[m])
    return seen, deps


def kahn(nodes, deps, last=None):
    nodes = set(nodes)
    indeg = {n: len([d for d in deps[n] if d in nodes]) for n in nodes}
    users = {n: [] for n in nodes}
    for n in nodes:
        for d in deps[n]:
            if d in nodes:
                users[d].append(n)
    order, ready = [], sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        pick = next((r for r in ready if r != last), ready[0])
        ready.remove(pick)
        order.append(pick)
        for u in users[pick]:
            indeg[u] -= 1
            if indeg[u] == 0:
                ready.append(u)
        ready.sort()
    if len(order) != len(nodes):
        raise SystemExit("cycle in import graph")
    return order


def cmd_topo(lean, out_order, out_outside):
    S, deps = closure(lean)
    non = [m for m in S if not is_axioms(m)]
    ax = [m for m in S if is_axioms(m)]
    notes = []
    # a non-Axioms module importing an Axioms module (directly or not) must follow it (topology first)
    full = kahn(S, deps, last=M7E)
    pos = {m: i for i, m in enumerate(full)}
    bad = sorted(m for m in non if any(is_axioms(d) for d in deps[m]))
    if bad:
        notes.append("non-Axioms modules importing an Axioms module (topology first): " + ", ".join(bad))
        order = full
    else:
        order = kahn(non, deps) + kahn(ax, deps, last=M7E)
    # sanity: every dependency precedes its user
    pos = {m: i for i, m in enumerate(order)}
    for m in order:
        for d in deps[m]:
            assert pos[d] < pos[m], (d, m)
    with open(out_order, "w", encoding="utf-8", newline="\n") as f:  # LF only (record 20261129-203831 failed on CRLF)
        f.write("\n".join(order) + "\n")
    allf = []
    for r, _, fs in os.walk(os.path.join(lean, "Goldbach")):
        for fn in fs:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(r, fn), lean).replace("\\", "/")
                allf.append(rel[:-5].replace("/", "."))
    outside = sorted(set(allf) - S)
    with open(out_outside, "w", encoding="utf-8", newline="\n") as f:
        f.write("# Goldbach/**/*.lean modules outside the import closure of Goldbach.lean (not part of the library build)\n")
        f.write("\n".join(outside) + ("\n" if outside else ""))
        for n in notes:
            f.write("# NOTE: " + n + "\n")
    print(f"closure {len(S)} modules (non-Axioms {len(non)}, Axioms {len(ax)}); outside {len(outside)}; "
          f"last = {order[-1]}; notes {len(notes)}")


def parse_log(text, mods):
    """Return status list [(lineno, symbol, verb, target)], first status per module, Built blocks, per-call built."""
    lines = text.splitlines()
    status, first, built_count, blocks, per_call = [], {}, {}, {}, []
    cur_block, cur_call = None, None
    for i, line in enumerate(lines):
        if MARK.match(line):
            cur_block = None
            m = re.match(r"^== lake build (\S+) start", line) or re.match(r"^== lake build \(root.* start", line)
            if m:
                cur_call = {"call": m.group(1) if m.lastindex else "Goldbach(root)", "built": []}
                per_call.append(cur_call)
            continue
        st = STATUS.match(line)
        if st:
            sym, verb, tgt = st.group(1), st.group(4), st.group(5)
            base = tgt.split(":")[0]
            status.append((i + 1, sym, verb, tgt))
            if base in mods or base == "Goldbach":
                if tgt == base:
                    first.setdefault(base, (verb, sym, i + 1))
                if verb == "Built" and tgt == base:
                    built_count[base] = built_count.get(base, 0) + 1
                    cur_block = base
                    blocks.setdefault(base, [])
                    if cur_call is not None:
                        cur_call["built"].append(base)
                    continue
            cur_block = None
            continue
        if line.startswith("Build completed"):
            cur_block = None
            continue
        if cur_block is not None:
            blocks[cur_block].append(line)
    return lines, status, first, built_count, blocks, per_call


def ax_entries(text):
    out, seen = [], set()
    for m in AX_ENTRY.finditer(text):
        e = " ".join(m.group(0).split())
        if e not in seen:
            seen.add(e)
            out.append(e)
    return out


def ax_list(entry):
    m = re.search(r"depends on axioms: \[([^\]]*)\]", entry)
    return [] if m is None else [a.strip() for a in m.group(1).split(",") if a.strip()]


def cmd_filterlog(full, out, order_file):
    mods = set(open(order_file, encoding="utf-8").read().split()) | {"Goldbach"}
    text = read(full, "")
    lines, status, first, built_count, blocks, per_call = parse_log(text, mods)
    keep_block = set()
    cur = None
    res = []
    for i, line in enumerate(lines):
        st = STATUS.match(line)
        if MARK.match(line) or line.startswith("Build completed"):
            cur = None
            res.append(line)
            continue
        if st:
            base = st.group(5).split(":")[0]
            cur = base if (st.group(4) == "Built" and st.group(5) == base and (base in mods or base == "Goldbach")) else None
            if base in mods or base == "Goldbach" or st.group(4) not in ("Replayed", "Ran"):
                res.append(line)
            continue
        if cur is not None or re.match(r"^\s*error", line) or "sorry" in line:
            res.append(line)
    open(out, "w", encoding="utf-8").write("\n".join(res) + "\n")
    print(f"filtered {len(res)} of {len(lines)} lines; {os.path.getsize(out)} bytes")


def tree_map(text):
    m = {}
    for line in (text or "").splitlines():
        mm = re.match(r"^([0-9a-f]{64}) \*(\S+)$", line.strip())
        if mm:
            m[mm.group(2)] = mm.group(1)
    return m


def cmd_metrics(argv):
    run, full, pre, lean, order_file, seed, build_s, total_s, calls_file = argv[:9]
    order = open(order_file, encoding="utf-8").read().split()
    mods = set(order)
    S_all = mods | {"Goldbach"}
    text = read(full, "")
    lines, status, first, built_count, blocks, per_call = parse_log(text, mods)
    res = {"experiment": "faz5_M8a", "run_dir": run, "seed": int(seed), "build_seconds": int(build_s),
           "total_seconds": int(total_s), "n_modules_closure": len(order), "n_modules_with_root": len(S_all)}
    crit = {}
    # (a) clean start
    moved = read(os.path.join(run, "moved_build.txt"), "")
    res["moved_build"] = moved.strip().splitlines()[:12]
    crit["a_clean_start"] = ("build_dir_after_move: absent" in moved) and ("moved_files:" in moved)
    # (b) every module Built exactly once, first status line Built, no Built outside S
    not_built = sorted(m for m in S_all if built_count.get(m, 0) != 1)
    first_not_built = sorted(m for m in S_all if first.get(m, ("none",))[0] != "Built")
    gb_status_targets = {s[3].split(":")[0] for s in status if s[3].startswith("Goldbach.")}
    built_outside = sorted(t for t in {s[3].split(":")[0] for s in status if s[2] == "Built"} if t not in S_all)
    res["b_built"] = {"n_built_goldbach": sum(1 for m in S_all if built_count.get(m, 0) >= 1),
                      "modules_not_built_exactly_once": not_built, "modules_first_status_not_built": first_not_built,
                      "built_targets_outside_closure": built_outside,
                      "goldbach_status_targets_outside_closure": sorted(gb_status_targets - S_all),
                      "status_verbs": {}, "calls_building_other_than_target": []}
    for s in status:
        k = f"{s[2]}"
        res["b_built"]["status_verbs"][k] = res["b_built"]["status_verbs"].get(k, 0) + 1
    for c in per_call:
        tgt = c["call"]
        if c["built"] != ([tgt] if tgt != "Goldbach(root)" else ["Goldbach"]):
            res["b_built"]["calls_building_other_than_target"].append(c)
    res["b_built"]["n_calls"] = len(per_call)
    crit["b_all_built"] = not not_built and not first_not_built and not built_outside and len(per_call) == len(S_all)
    # (c) exit codes
    calls = [l.split() for l in read(calls_file, "").splitlines() if l.strip()]
    rcs = {c[0]: int(c[1]) for c in calls if len(c) >= 2}
    res["c_exit_codes"] = {"n_calls_recorded": len(rcs), "nonzero": {k: v for k, v in rcs.items() if v != 0},
                           "root_exit": rcs.get("ROOT")}
    crit["c_root_exit0"] = rcs.get("ROOT") == 0 and len(rcs) == len(S_all) and all(v == 0 for v in rcs.values())
    # (d) errors, (e) sorry
    err = [l for l in lines if re.match(r"^\s*error", l) or ": error:" in l]
    fail = [s for s in status if s[1] == "✖"]
    sorry = [l for l in lines if "declaration uses 'sorry'" in l]
    res["d_error_lines"], res["d_failed_status"], res["e_sorry_warnings"] = len(err), len(fail), len(sorry)
    res["d_error_examples"] = err[:5]
    crit["d_no_errors"] = not err and not fail
    crit["e_no_sorry"] = not sorry
    # (f) forbidden
    hits_lib, hits_out = [], []
    srcs = ["Goldbach.lean"] + [m.replace(".", "/") + ".lean" for m in sorted(mods)]
    allsrc = []
    for r, _, fs in os.walk(os.path.join(lean, "Goldbach")):
        for fn in fs:
            if fn.endswith(".lean"):
                allsrc.append(os.path.relpath(os.path.join(r, fn), lean).replace("\\", "/"))
    for rel in sorted(set(allsrc) | {"Goldbach.lean"}):
        code = strip_lean_comments(read(os.path.join(lean, rel), ""), keep_lines=True)
        for k, line in enumerate(code.splitlines(), 1):
            if FORBIDDEN.search(line):
                (hits_lib if rel in srcs else hits_out).append(f"{rel}:{k}: {line.strip()}")
    fs_new = read(os.path.join(run, "forbidden_scan.txt"), "")
    fs_pre = read(os.path.join(pre, "forbidden_scan.txt"), None)
    res["f_forbidden"] = {"n_library_files": len(srcs), "n_all_files": len(set(allsrc)) + 1, "library_hits": hits_lib,
                          "outside_closure_hits_info": hits_out, "raw_grep_lines": len(fs_new.splitlines()),
                          "raw_grep_same_as_m8pre": fs_new == fs_pre}
    crit["f_forbidden_zero"] = not hits_lib and len(srcs) > 100 and fs_new == fs_pre
    # (g) axioms
    g = {}
    pa, pa_pre = read(os.path.join(run, "print_axioms.txt"), ""), read(os.path.join(pre, "print_axioms.txt"), None)
    hc, hc_pre = read(os.path.join(run, "hypcheck.txt"), ""), read(os.path.join(pre, "hypcheck.txt"), None)
    g["g1_print_axioms_same"] = pa == pa_pre and len(pa.splitlines()) > 0
    g["g1_n"] = len(pa.splitlines())
    g["g2_hypcheck_same"] = hc == hc_pre and len(hc.splitlines()) > 0
    g["g2_n"] = len(hc.splitlines())
    ent = ax_entries(text)
    ent_pre = ax_entries(read(os.path.join(pre, "build_log.txt"), ""))
    open(os.path.join(run, "print_axioms_all.txt"), "w", encoding="utf-8").write("\n".join(ent) + "\n")
    g["g3_n_unique_entries"], g["g3_n_unique_entries_m8pre"] = len(ent), len(ent_pre)
    g["g3_only_m8a"] = sorted(set(ent) - set(ent_pre))[:20]
    g["g3_only_m8pre"] = sorted(set(ent_pre) - set(ent))[:20]
    g["g3_set_same"] = set(ent) == set(ent_pre) and len(ent) > 0
    nonstd = [e for e in ent if not set(ax_list(e)) <= STD]
    g["g4_nonstandard"] = nonstd[:20]
    g["g4_all_standard_subset"] = not nonstd
    fc, fc_pre = read(os.path.join(run, "final_check.txt"), ""), read(os.path.join(pre, "final_check.txt"), None)
    fin = {}
    for n in FINALS:
        m = re.search(r"'" + re.escape(n) + r"' depends on axioms: \[([^\]]*)\]", fc)
        fin[n] = None if m is None else sorted(a.strip() for a in m.group(1).split(","))
    g["g5_final_axioms"] = fin
    g["g5_finaldefeq_ok"] = len(re.findall(r"FINALDEFEQ \S+ ok=true", fc))
    g["g5_final_check_same"] = fc == fc_pre
    g["g5_ok"] = (fc == fc_pre and all(v == sorted(STD) for v in fin.values()) and g["g5_finaldefeq_ok"] == 2)
    res["g_axioms"] = g
    crit["g_axioms_same"] = all(g[k] for k in ("g1_print_axioms_same", "g2_hypcheck_same", "g3_set_same",
                                               "g4_all_standard_subset", "g5_ok"))
    # (h) declaration dump (<internal> T3)
    h = {}
    for mine, theirs, key in (("decl_dump.txt", "decl_dump_after.txt", "dump"),
                              ("decl_signatures.txt", "decl_signatures_after.txt", "signatures")):
        a, b = os.path.join(run, mine), os.path.join(pre, theirs)
        h[key + "_bytes_identical"] = os.path.exists(a) and os.path.exists(b) and open(a, "rb").read() == open(b, "rb").read()
        h[key + "_lines"] = len(read(a, "").splitlines())
        h[key + "_lines_m8pre"] = len(read(b, "").splitlines())
        h[key + "_sha256"] = sha_file(a) if os.path.exists(a) else None
        h[key + "_sha256_m8pre"] = sha_file(b) if os.path.exists(b) else None
    res["h_decl_dump"] = h
    crit["h_decl_dump_same"] = h["dump_bytes_identical"] and h["signatures_bytes_identical"] and h["dump_lines"] == 5493
    # (i) sources
    env = read(os.path.join(run, "env.txt"), "")
    start = tree_map(env.split("--- sha256 (source tree at record start)")[-1].split("--- end source tree")[0])
    end_t = read(os.path.join(run, "sources_sha256_end.txt"), "")
    end = tree_map(end_t)
    pre_end = tree_map(read(os.path.join(pre, "sources_sha256_end.txt"), ""))
    lean_keys = [k for k in start if k.startswith("code/lean/")]
    lean_diff = sorted(k for k in set(lean_keys) | {k for k in pre_end if k.startswith("code/lean/")}
                       if start.get(k) != pre_end.get(k))
    psha = read(os.path.join(run, "prereg_sha256.txt"), "").split()[0] if os.path.exists(os.path.join(run, "prereg_sha256.txt")) else None
    res["i_sources"] = {"n_files_start": len(start), "n_files_end": len(end), "start_eq_end": start == end and len(start) > 0,
                        "changed": sorted(k for k in set(start) | set(end) if start.get(k) != end.get(k)),
                        "n_lean_files": len(lean_keys), "lean_diff_vs_m8pre_end": lean_diff,
                        "prereg_sha_now": sha_file(os.path.join(run, "prereg.md")), "prereg_sha_recorded": psha}
    crit["i_sources_unchanged"] = (start == end and len(start) > 100 and not lean_diff
                                   and res["i_sources"]["prereg_sha_now"] == psha)
    # (j) packages untouched
    pk = read(os.path.join(run, "packages_newer.txt"), "")
    m = re.search(r"newer_files: (\d+)", pk)
    res["j_packages_newer_files"] = None if m is None else int(m.group(1))
    nb_mathlib = [s for s in status if s[2] == "Built" and not s[3].startswith("Goldbach")]
    res["j_non_goldbach_built_status"] = len(nb_mathlib)
    crit["j_packages_untouched"] = res["j_packages_newer_files"] == 0 and not nb_mathlib
    # (k) time
    crit["k_time_ok"] = int(total_s) < 7200
    res["per_module_seconds_top10"] = []
    res["criteria"] = crit
    res["all_success_criteria"] = all(crit.values())
    json.dump(res, open(os.path.join(run, "metrics.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    for k, v in crit.items():
        print(k, v)
    print("all_success_criteria", res["all_success_criteria"])
    return 0 if res["all_success_criteria"] else 1


def cmd_dry(log, order_file, out):
    order = open(order_file, encoding="utf-8").read().split()
    mods = set(order)
    text = read(log, "")
    lines, status, first, built_count, blocks, per_call = parse_log(text, mods)
    verbs = {}
    for s in status:
        verbs[s[2]] = verbs.get(s[2], 0) + 1
    S_all = mods | {"Goldbach"}
    ent = ax_entries(text)
    r = {"status_verbs": verbs, "n_built_goldbach": sum(1 for m in S_all if built_count.get(m, 0) >= 1),
         "first_status_not_built": len([m for m in S_all if first.get(m, ("none",))[0] != "Built"]),
         "b_all_built_expected_false": not [m for m in S_all if built_count.get(m, 0) != 1],
         "n_calls": len(per_call), "n_unique_axiom_entries": len(ent),
         "nonstandard": [e for e in ent if not set(ax_list(e)) <= STD][:5],
         "error_lines": len([l for l in lines if re.match(r"^\s*error", l) or ": error:" in l]),
         "sorry": len([l for l in lines if "declaration uses 'sorry'" in l]),
         "m7e_block_lines": len(blocks.get(M7E, []))}
    json.dump(r, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(json.dumps(r, ensure_ascii=False))


def main():
    a = sys.argv[1:]
    if a[0] == "topo":
        cmd_topo(*a[1:4])
    elif a[0] == "filterlog":
        cmd_filterlog(*a[1:4])
    elif a[0] == "metrics":
        sys.exit(cmd_metrics(a[1:]))
    elif a[0] == "dry":
        cmd_dry(*a[1:4])
    else:
        raise SystemExit("unknown command")


if __name__ == "__main__":
    main()
