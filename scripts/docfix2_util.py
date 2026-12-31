"""Phase 5 docfix2 (<internal> 20261130-1810 C1): comment-only edit of Goldbach/Statement.lean and
Goldbach/StatementBridge.lean. Helper for code/scripts/faz5_docfix2_run.sh.

Subcommands
  strip <old_dir> <out_json>
      Comment-stripped sha256 (rule R1-R5 of code/scripts/statement_hash.py, function lean_rule, unchanged) of the
      old copies (<old_dir>/Statement.lean, StatementBridge.lean) and of the current files in code/lean/Goldbach;
      full-file sha256 of both.
  metrics <run> <out> <freeze_run>
      Criteria a-e of the brief (see <run>/prereg.md) -> <run>/metrics.json; exit 0 iff all true.
Python: <data>/venv/Scripts/python.exe -B
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from statement_hash import lean_rule  # noqa: E402  (R1-R5; module has no side effects on import)
from runrec import ROOT, sha256_bytes, sha256_file  # noqa: E402

FILES = ["Statement.lean", "StatementBridge.lean"]
STMT_STRIPPED_EXPECTED = "04ccd73dbd8d27c5e5eb2bc771abeeea01f77a54adfb02371c289631fa1eeca0"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHANGED_OLEAN = {"./lib/lean/Goldbach/Statement.olean", "./lib/lean/Goldbach/StatementBridge.olean",
                 "./lib/lean/Goldbach.olean"}
CRITERIA = ["a_comment_only", "b_incremental_build", "c_leanchecker", "d_print_axioms", "e_negative_tests"]


def read(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read()


def hashes(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+?)\s*$", line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


def stripped_sha(p):
    raw = open(p, "rb").read().decode("utf-8")
    t = lean_rule(raw)
    return sha256_bytes(t.encode("utf-8")), t.count("\n")


def strip(old_dir, out_json):
    res = {}
    for f in FILES:
        old = os.path.join(old_dir, f)
        new = os.path.join(ROOT, "code", "lean", "Goldbach", f)
        so, lo = stripped_sha(old)
        sn, ln = stripped_sha(new)
        res[f] = {"old_full_sha256": sha256_file(old), "new_full_sha256": sha256_file(new),
                  "old_stripped_sha256": so, "new_stripped_sha256": sn,
                  "old_stripped_lines": lo, "new_stripped_lines": ln}
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1)
    print("DOCFIX2_STRIP " + json.dumps(res))


def calls(run):
    d = {}
    p = os.path.join(run, "calls.txt")
    if os.path.exists(p):
        for line in read(p).splitlines():
            parts = line.split()
            if len(parts) >= 4:
                d[parts[0]] = {"exit": int(parts[1]), "seconds": int(parts[2]), "stderr_bytes": int(parts[3])}
    return d


def out(o, tag, ext="out"):
    p = os.path.join(o, tag + "." + ext)
    return read(p) if os.path.exists(p) else None


def err_lines(text):
    return [ln for ln in (text or "").splitlines() if re.search(r"^\s*error[:(]|:\d+:\d+: error[:(]", ln)]


def ok_step(c, o, tag):
    t = (out(o, tag) or "") + "\n" + (out(o, tag, "err") or "")
    return c.get(tag, {}).get("exit") == 0 and not err_lines(t) and "declaration uses 'sorry'" not in t


def metrics(run, o, freeze_run):
    c = calls(run)
    crit, M = {}, {"experiment": "faz5_docfix (docfix2: critic 20261130-1810 C1)"}
    M["prereg_check"] = read(os.path.join(run, "prereg_check.txt")).strip()
    # ---- a
    sj = json.load(open(os.path.join(run, "strip.json"), encoding="utf-8"))
    fz_src = hashes(os.path.join(freeze_run, "sources_sha256.txt"))
    M["strip"] = sj
    a_s, a_b = sj["Statement.lean"], sj["StatementBridge.lean"]
    src_s = hashes(os.path.join(run, "sources_sha256_start.txt"))
    src_e = hashes(os.path.join(run, "sources_sha256_end.txt"))
    lean_paths = [p for p in fz_src if p.startswith("code/lean/")]
    other_changed = sorted(p for p in lean_paths if p not in ("code/lean/Goldbach/Statement.lean",
                                                               "code/lean/Goldbach/StatementBridge.lean")
                           and src_s.get(p) != fz_src[p])
    M["sources"] = {"n_freeze_code_lean": len(lean_paths), "other_code_lean_files_changed_vs_freeze": other_changed,
                    "only_in_start": sorted(p for p in src_s if p.startswith("code/lean/") and p not in fz_src),
                    "start_eq_end": src_s == src_e}
    crit["a_comment_only"] = (
        M["prereg_check"].startswith("ok ")
        and a_s["old_full_sha256"] == fz_src.get("code/lean/Goldbach/Statement.lean")
        and a_b["old_full_sha256"] == fz_src.get("code/lean/Goldbach/StatementBridge.lean")
        and a_s["old_stripped_sha256"] == STMT_STRIPPED_EXPECTED
        and a_s["new_stripped_sha256"] == STMT_STRIPPED_EXPECTED
        and a_b["new_stripped_sha256"] == a_b["old_stripped_sha256"]
        and a_s["new_full_sha256"] != a_s["old_full_sha256"]
        and a_b["new_full_sha256"] != a_b["old_full_sha256"]
        and src_s.get("code/lean/Goldbach/Statement.lean") == a_s["new_full_sha256"]
        and src_s.get("code/lean/Goldbach/StatementBridge.lean") == a_b["new_full_sha256"]
        and not other_changed and not M["sources"]["only_in_start"] and M["sources"]["start_eq_end"])
    # ---- b
    fz_b = hashes(os.path.join(freeze_run, "build_sha256.txt"))
    bs = hashes(os.path.join(run, "build_sha256_start.txt"))
    be = hashes(os.path.join(run, "build_sha256_end.txt"))
    is_o = lambda p: p.endswith(".olean")  # noqa: E731
    fo = {p: h for p, h in fz_b.items() if is_o(p)}
    so = {p: h for p, h in bs.items() if is_o(p)}
    eo = {p: h for p, h in be.items() if is_o(p)}
    others = sorted(set(fo) - CHANGED_OLEAN)
    built = {}
    for tag in ("build_Statement", "build_StatementBridge", "build_root"):
        built[tag] = re.findall(r"Built (\S+)", out(o, tag) or "")
    all_built = sorted({x for v in built.values() for x in v})
    diff_all = sorted(p for p in set(fz_b) | set(be) if fz_b.get(p) != be.get(p))
    allowed_re = re.compile(r"^\./(lib/lean|ir)/Goldbach(/Statement|/StatementBridge)?\.[^/]+$")
    M["build"] = {
        "built_lines": built, "built_modules": all_built,
        "n_olean_freeze": len(fo), "n_olean_end": len(eo), "n_other_olean": len(others),
        "start_all_build_files_eq_freeze": bs == fz_b,
        "end_other_olean_equal": sum(1 for p in others if eo.get(p) == fo[p]),
        "end_other_olean_differ_or_missing": [p for p in others if eo.get(p) != fo[p]],
        "olean_only_in_end": sorted(set(eo) - set(fo)),
        "changed_olean": sorted(p for p in CHANGED_OLEAN if eo.get(p) != fo.get(p)),
        "all_build_files_changed_vs_freeze": diff_all,
        "all_build_files_changed_outside_allowed": [p for p in diff_all if not allowed_re.match(p)],
        "new_sha256": {p: eo.get(p) for p in sorted(CHANGED_OLEAN)}}
    b = M["build"]
    crit["b_incremental_build"] = (
        all(ok_step(c, o, t) for t in built)
        and set(all_built) == {"Goldbach.Statement", "Goldbach.StatementBridge", "Goldbach"}
        and b["start_all_build_files_eq_freeze"]
        and len(fo) == 132 and len(others) == 129 and b["end_other_olean_equal"] == 129
        and not b["olean_only_in_end"] and set(eo) == set(fo)
        and set(b["changed_olean"]) >= {"./lib/lean/Goldbach/Statement.olean"}
        and not b["all_build_files_changed_outside_allowed"])
    # ---- c
    lc = {}
    for tag, mod in (("lc_Statement", "Goldbach.Statement"), ("lc_StatementBridge", "Goldbach.StatementBridge")):
        so_ = [ln for ln in (out(o, tag) or "").splitlines() if ln.strip()]
        lc[tag] = {"exit": c.get(tag, {}).get("exit"), "stdout": so_, "stderr_bytes": len(out(o, tag, "err") or "")}
        lc[tag]["ok"] = lc[tag]["exit"] == 0 and lc[tag]["stderr_bytes"] == 0 and so_ == ["replaying " + mod]
    rs = out(o, "rs_root") or ""
    lc["rs_root"] = {"exit": c.get("rs_root", {}).get("exit"), "stdout": rs.splitlines(),
                     "stderr_bytes": len(out(o, "rs_root", "err") or "")}
    lc["rs_root"]["ok"] = (lc["rs_root"]["exit"] == 0 and lc["rs_root"]["stderr_bytes"] == 0
                           and "M8B_ROOT_OK Goldbach" in rs.splitlines())
    M["leanchecker"] = lc
    crit["c_leanchecker"] = all(v["ok"] for v in lc.values())
    # ---- d
    ax_txt = (out(o, "axioms") or "") + "\n" + (out(o, "axioms", "err") or "")
    pa = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ax_txt))
    want = ["Goldbach.Final.final_theoremA", "StatementBridge.mainTheorem_holds", "StatementBridge.corollary_holds"]
    M["print_axioms"] = {n: sorted(x.strip() for x in pa[n].split(",")) if n in pa else None for n in want}
    crit["d_print_axioms"] = (ok_step(c, o, "axioms")
                              and all(M["print_axioms"][n] is not None and set(M["print_axioms"][n]) <= STD_AXIOMS
                                      for n in want))
    # ---- e
    mk = json.load(open(os.path.join(o, "neg", "mkneg.json"), encoding="utf-8"))
    nj = {}
    for v in ("P", "N1", "N2"):
        t = (out(o, "neg_" + v) or "") + "\n" + (out(o, "neg_" + v, "err") or "")
        el = err_lines(t)
        first = mk[v]["bridge_first_line"]
        nums = [int(m.group(1)) for m in (re.search(r"\.lean:(\d+):\d+: error", ln) for ln in el) if m]
        nj[v] = {"exit": c.get("neg_" + v, {}).get("exit"), "n_error_lines": len(el), "error_line_numbers": nums,
                 "bridge_first_line": first, "all_errors_in_bridge_part": bool(nums) and all(n >= first for n in nums),
                 "replacements": mk[v]["replacements"], "first_error_text": el[:3]}
    M["negative_tests"] = nj
    crit["e_negative_tests"] = (
        nj["P"]["exit"] == 0 and nj["P"]["n_error_lines"] == 0
        and all(nj[v]["exit"] not in (0, None) and nj[v]["n_error_lines"] > 0 and nj[v]["all_errors_in_bridge_part"]
                and all(k >= 1 for k in nj[v]["replacements"].values()) for v in ("N1", "N2")))
    M["criteria"] = {k: bool(crit[k]) for k in CRITERIA}
    M["all_success_criteria"] = all(M["criteria"].values())
    M["calls"] = c
    M["new_full_sha256"] = {"code/lean/Goldbach/Statement.lean": a_s["new_full_sha256"],
                            "code/lean/Goldbach/StatementBridge.lean": a_b["new_full_sha256"]}
    M["stripped_sha256_rule_R1_R5"] = {"code/lean/Goldbach/Statement.lean": a_s["new_stripped_sha256"],
                                       "code/lean/Goldbach/StatementBridge.lean": a_b["new_stripped_sha256"]}
    M["freeze_reference"] = os.path.relpath(freeze_run, ROOT).replace("\\", "/")
    with open(os.path.join(run, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(M, f, indent=1, ensure_ascii=False)
    print("DOCFIX2_METRICS all_success=%s failed=%s" % (M["all_success_criteria"],
                                                       [k for k, v in M["criteria"].items() if not v]))
    return 0 if M["all_success_criteria"] else 1


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "strip":
        strip(*sys.argv[2:4])
    elif cmd == "metrics":
        sys.exit(metrics(*sys.argv[2:5]))
    else:
        print("unknown subcommand")
        sys.exit(2)
