"""Helpers for faz5_M8pre (results/faz5_M8pre/<STAMP>/prereg.md).

  python -B m8pre_util.py cmp_m7e <sha_list> <m7e_env.txt> <out.json>
      P1: compare the sha256 list of the Lean sources with the Lean-source lines of the M7e env.txt.
  python -B m8pre_util.py comments <orig_dir> <lean_dir> <out.json> <file> [<file> ...]
      development aid: comment-only token check for the given files (relative to code/lean).
  python -B m8pre_util.py metrics <run_dir> <orig_dir> <lean_dir> <build_rc> <seed> <build_s> <total_s> [--inputs <dir>]
      all prereg criteria (a)-(h) -> <run_dir>/metrics.json (or, with --inputs, read the record inputs from <dir>
      and write <dir>/metrics.json; used by the negative test).
  python -B m8pre_util.py negtest <run_dir> <orig_dir> <lean_dir> <out_dir>
      criterion (i): P (unmodified copy) and N1-N9 (one corrupted input each) -> <out_dir>/negative_test_summary.json.
Deterministic; no randomness.
"""
import difflib
import hashlib
import json
import os
import re
import shutil
import sys

STD = {"propext", "Classical.choice", "Quot.sound"}
# prereg D (comment-only files; VarP4bTcal and VarP4b4 are D+H and are checked by (e) instead)
D_FILES = ["Goldbach/TheoremA.lean", "Goldbach/Elementary/Chebyshev.lean", "Goldbach/Analytic/GaussSums.lean",
           "Goldbach/Analytic/VarAssembly.lean", "Goldbach/Analytic/VarBridges.lean", "Goldbach/Analytic/VarP4c.lean",
           "Goldbach/Analytic/VarP4b.lean", "Goldbach/Analytic/VarP4bArith.lean", "Goldbach/Analytic/VarP4e.lean",
           "Goldbach/Analytic/VarP4e3.lean", "Goldbach/Analytic/VarP4a2.lean", "Goldbach/Analytic/VarP4a45.lean",
           "Goldbach/Analytic/VarImaj.lean", "Goldbach/Analytic/VarP4a3.lean", "Goldbach/Analytic/Montage.lean",
           "Goldbach/Analytic/M7eAxioms.lean", "Goldbach/Analytic/CoreIntegrals.lean",
           "Goldbach/Analytic/ParsevalP1.lean",
           # ADDENDUM 1: stale "paper only / not assembled" notes (A4(e), Prop. K̄*) in two Cert files
           "Goldbach/Cert/Close2c.lean", "Goldbach/Cert/Close2d.lean"]
DH_FILES = ["Goldbach/Analytic/VarP4bTcal.lean", "Goldbach/Analytic/VarP4b4.lean"]
NEW_FILES = ["Goldbach/Final.lean"]
ROOT_FILE = "Goldbach.lean"
MAIN = ["Goldbach.TheoremA_used", "Goldbach.CorollaryC_used", "Goldbach.GRHHyp", "Goldbach.D1_used", "Goldbach.D2_BW",
        "Goldbach.D1_BMOR", "Goldbach.E", "Goldbach.Elementary.PropKstar_analytic", "Goldbach.C_A", "Goldbach.X0_A",
        "Goldbach.Analytic.LowOrder.theoremA_used_holds", "Goldbach.Analytic.LowOrder.corollaryC_used_holds",
        "Goldbach.Analytic.LowOrder.propKstar_analytic_holds"]
ALLOWED_MODS = {"Goldbach.Analytic.VarP4bTcal", "Goldbach.Analytic.VarP4b4", "Goldbach.Final"}
META_KEYS = ("HYPCHECK", "DEEPCHECK", "ALLBMOR", "COE instCoe", "STMTEQ", "BRIDGE_TYPE", "BINDERS", "TYPECONST",
             "PKCHECK", "HYPS ")
FORBIDDEN = re.compile(r"\bsorry\b|\badmit\b|native_decide|^\s*(private\s+|protected\s+)?axiom\b|\bimplemented_by\b"
                       r"|\bunsafe\b|\bextern\b|skipKernelTC|set_option\s+debug")
SHA_LINE = re.compile(r"^([0-9a-f]{64}) \*(\S+)$")


def strip_lean_comments(s, keep_lines=False):
    """Remove Lean comments (`--`, nested `/- -/` incl. docstrings); string literals are kept.
    Without keep_lines returns the whitespace-separated token list. (cp of faz5_docfix_util.py)"""
    out, i, n, depth = [], 0, len(s), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str:
            if s.startswith("/-", i):
                depth, i = 1, i + 2
                continue
            if s.startswith("--", i):
                j = s.find("\n", i)
                j = n if j < 0 else j
                if keep_lines:
                    out.append(" " * (j - i))
                i = j
                continue
            if s[i] == '"':
                in_str = True
            out.append(s[i]); i += 1
        elif in_str:
            if s[i] == "\\" and i + 1 < n:
                out.append(s[i:i + 2]); i += 2; continue
            if s[i] == '"':
                in_str = False
            out.append(s[i]); i += 1
        else:
            if s.startswith("/-", i):
                depth += 1; i += 2
            elif s.startswith("-/", i):
                depth -= 1; i += 2
            else:
                if keep_lines:
                    out.append("\n" if s[i] == "\n" else " ")
                i += 1
    return "".join(out) if keep_lines else "".join(out).split()


def sha_file(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def read(p, default=""):
    return open(p, encoding="utf-8", errors="replace").read() if os.path.exists(p) else default


def sha_lines(text, lean_only=True):
    m = {}
    for line in text.splitlines():
        mm = SHA_LINE.match(line.strip())
        if mm and (not lean_only or (mm.group(2).endswith(".lean") and not mm.group(2).startswith("code/"))):
            m[mm.group(2)] = mm.group(1)
    return m


def axioms_map(text):
    m = {}
    for mm in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        ax = [] if mm.group(3) is None else [a.strip() for a in mm.group(3).replace("\n", " ").split(",") if a.strip()]
        m[mm.group(1)] = sorted(ax)
    return m


def dump_map(text):
    m = {}
    for line in text.splitlines():
        p = line.split(" ")
        if len(p) == 5:
            m[p[0]] = p
    return m


def comment_check(orig, lean, files):
    res = {}
    for f in files:
        a = read(os.path.join(orig, f))
        b = read(os.path.join(lean, f))
        d = list(difflib.unified_diff(a.splitlines(True), b.splitlines(True), "orig/" + f, "new/" + f))
        res[f] = {"changed_bytes": a != b,
                  "diff_lines": sum(1 for x in d if x[:1] in "+-" and x[:3] not in ("+++", "---")),
                  "code_tokens_identical": strip_lean_comments(a) == strip_lean_comments(b) and len(a) > 0,
                  "sha256_before": hashlib.sha256(a.encode("utf-8")).hexdigest(),
                  "sha256_after": hashlib.sha256(b.encode("utf-8")).hexdigest()}
        res[f]["_diff"] = "".join(d)
    return res


def cmd_cmp_m7e(sha_list, env, out):
    a = sha_lines(read(sha_list))
    b = sha_lines(read(env))
    res = {"n_now": len(a), "n_m7e": len(b), "identical": a == b and len(a) > 0,
           "only_now": sorted(set(a) - set(b)), "only_m7e": sorted(set(b) - set(a)),
           "differs": sorted(k for k in set(a) & set(b) if a[k] != b[k])}
    json.dump(res, open(out, "w", encoding="utf-8"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if res["identical"] else 1


def cmd_comments(orig, lean, out, files):
    res = comment_check(orig, lean, files)
    for f, v in res.items():
        print(f, "changed" if v["changed_bytes"] else "same", "tokens_identical" if v["code_tokens_identical"]
              else "TOKENS DIFFER", v["diff_lines"])
    json.dump({k: {kk: vv for kk, vv in v.items() if kk != "_diff"} for k, v in res.items()},
              open(out, "w", encoding="utf-8"), indent=1)
    return 0 if all(v["code_tokens_identical"] for v in res.values()) else 1


def compute(run, inp, orig, lean, rc, seed, build_s, total_s):
    """All criteria (a)-(h). `inp` holds the record inputs (= run dir, or a negative-test copy)."""
    res = {"experiment": "faz5_M8pre", "run_dir": run.replace("\\", "/"), "inputs_dir": inp.replace("\\", "/"),
           "seed": int(seed), "build_exit_code": int(rc), "build_seconds": int(build_s), "total_seconds": int(total_s)}
    crit = {}
    # (a)
    blog = read(os.path.join(inp, "build_log.txt"))
    res["build_error_lines"] = sum(1 for x in blog.splitlines() if "error:" in x)
    crit["a_build"] = int(rc) == 0 and res["build_error_lines"] == 0 and len(blog) > 0
    # (b) forbidden patterns in code with comments removed (sources as listed in the end-of-record tree)
    hits_lib, hits_pilot = [], []
    srcdir = lean
    srcs = [ROOT_FILE] + sorted(os.path.relpath(os.path.join(dp, f), srcdir).replace(os.sep, "/")
                                for dp, _, fs in os.walk(os.path.join(srcdir, "Goldbach")) for f in fs
                                if f.endswith(".lean"))
    for rel in srcs:
        code = strip_lean_comments(read(os.path.join(srcdir, rel)), keep_lines=True)
        for k, line in enumerate(code.split("\n"), 1):
            if FORBIDDEN.search(line):
                (hits_pilot if rel.startswith("Goldbach/Pilot/") else hits_lib).append(f"{rel}:{k}: {line.strip()}")
    res["forbidden_code_only"] = {"n_files": len(srcs), "library_hits": hits_lib, "pilot_hits_info": len(hits_pilot)}
    crit["b_forbidden"] = len(hits_lib) == 0 and len(srcs) > 100
    # (c) comment-only
    co = comment_check(orig, srcdir, D_FILES)
    for f, v in co.items():
        if inp == run:
            open(os.path.join(run, "diffs", f.replace("/", "_") + ".diff"), "w", encoding="utf-8",
                 newline="\n").write(v.pop("_diff"))
        else:
            v.pop("_diff")
    dh = comment_check(orig, srcdir, DH_FILES + [ROOT_FILE])
    for f, v in dh.items():
        if inp == run:
            open(os.path.join(run, "diffs", f.replace("/", "_") + ".diff"), "w", encoding="utf-8",
                 newline="\n").write(v.pop("_diff"))
        else:
            v.pop("_diff")
    res["c_comment_only"] = co
    res["c_code_changed_files_info"] = dh
    crit["c_comment_only"] = all(v["code_tokens_identical"] for v in co.values()) and \
        sum(1 for v in co.values() if v["changed_bytes"]) > 0
    # (d) main names
    db = dump_map(read(os.path.join(inp, "decl_dump_before.txt")))
    da = dump_map(read(os.path.join(inp, "decl_dump_after.txt")))
    md = {}
    for n in MAIN:
        md[n] = {"before": " ".join(db[n][1:]) if n in db else None, "after": " ".join(da[n][1:]) if n in da else None}
        md[n]["identical"] = md[n]["before"] is not None and md[n]["before"] == md[n]["after"]
    # prereg (d) compares the `#print` texts; the first line "declarations dumped: <n>" is the dump counter (it
    # changes by design when Final.lean adds two constants) and is excluded (fix after record 20261129-201936,
    # prereg_corrections.md there)
    def _sig(p):
        return "\n".join(x for x in read(p).splitlines() if not x.startswith("declarations dumped:"))
    sb = _sig(os.path.join(inp, "decl_signatures_before.txt"))
    sa = _sig(os.path.join(inp, "decl_signatures_after.txt"))
    res["d_main_names"] = md
    res["d_signatures_identical"] = sb == sa and len(sa) > 0
    crit["d_main_names"] = all(v["identical"] for v in md.values()) and res["d_signatures_identical"]
    # (e) global dump
    changed = sorted(n for n in set(db) & set(da) if db[n] != da[n])
    added = sorted(set(da) - set(db))
    removed = sorted(set(db) - set(da))
    bad = [n for n in changed if db[n][4] not in ALLOWED_MODS and da[n][4] not in ALLOWED_MODS]
    bad += [n for n in added if da[n][4] not in ALLOWED_MODS]
    bad += [n for n in removed if db[n][4] not in ALLOWED_MODS]
    ntc = "Goldbach.Analytic.LowOrder.norm_Tcal_le_cert"
    nnh = "Goldbach.Analytic.LowOrder.norm_Tcal_le_cert_nohyp"
    fc = read(os.path.join(inp, "final_check.txt"))
    # `#check @norm_Tcal_le_cert` block (until the next `#print axioms` line); an anonymous hypothesis `hvp` would be
    # printed as the premise `0 ≤ Goldbach.Analytic.LowOrder.varpi N n →`
    mtc = re.search(r"@Goldbach\.Analytic\.LowOrder\.norm_Tcal_le_cert : .*?(?=\n'|\Z)", fc, re.S)
    res["e_decl_dump"] = {"n_before": len(db), "n_after": len(da), "changed": changed, "added": added,
                          "removed": removed, "outside_allowed_modules": bad,
                          "norm_Tcal_le_cert_type_changed": ntc in db and ntc in da and db[ntc][2] != da[ntc][2],
                          "norm_Tcal_le_cert_check_has_hvp": bool(mtc and ("hvp" in mtc.group(0) or re.search(
                              r"0 ≤ Goldbach\.Analytic\.LowOrder\.varpi N n\s*→", mtc.group(0)))),
                          "norm_Tcal_le_cert_check_found": bool(mtc),
                          "norm_Tcal_le_cert_nohyp_type_same": nnh in db and nnh in da and db[nnh][2] == da[nnh][2]}
    e = res["e_decl_dump"]
    crit["e_decl_dump"] = (len(da) > 0 and not bad and "Goldbach.Final.final_theoremA" in added
                           and "Goldbach.Final.final_corollaryC" in added and e["norm_Tcal_le_cert_type_changed"]
                           and e["norm_Tcal_le_cert_check_found"] and not e["norm_Tcal_le_cert_check_has_hvp"]
                           and e["norm_Tcal_le_cert_nohyp_type_same"])
    # (f) Final
    fax = axioms_map(fc)
    fin = {}
    for n, want in (("Goldbach.Final.final_theoremA", ["Goldbach.D1_used", "Goldbach.D2_BW", "Goldbach.E",
                                                       "Goldbach.GRHHyp"]),
                    ("Goldbach.Final.final_corollaryC", ["Goldbach.BinaryGoldbachUpTo", "Goldbach.D1_used",
                                                         "Goldbach.D2_BW", "Goldbach.E", "Goldbach.GRHHyp"])):
        mc = re.search(r"FINALCONSTS " + re.escape(n) + r" \[([^\]]*)\]", fc)
        consts = sorted(x.strip() for x in mc.group(1).split(",") if x.strip()) if mc else None
        mdq = re.search(r"FINALDEFEQ " + re.escape(n) + r" ok=(\w+)", fc)
        fin[n] = {"axioms": fax.get(n), "goldbach_consts_in_type": consts, "expected_consts": want,
                  "defeq_with_used_statement": mdq.group(1) if mdq else None}
        fin[n]["ok"] = (fax.get(n) is not None and set(fax[n]) <= STD and consts == want
                        and fin[n]["defeq_with_used_statement"] == "true")
    res["f_final"] = fin
    crit["f_final"] = all(v["ok"] for v in fin.values())
    # (g) regression
    now = axioms_map(blog)
    prev_ax = axioms_map(read(os.path.join(inp, "m7e_print_axioms.txt")))
    common = sorted(set(now) & set(prev_ax))
    # meta lines of the M7eAxioms section of the build log (hypcheck.txt, extracted as in faz5_M7e_build.sh)
    meta_now = sorted(x.strip() for x in read(os.path.join(inp, "hypcheck.txt")).splitlines()
                      if any(k in x for k in META_KEYS))
    # build-log meta lines carry a "info: <file>:<line>:<col>: " prefix; keep only the message
    meta_now = sorted(re.sub(r"^.*?(?=(HYPCHECK|DEEPCHECK|ALLBMOR|COE instCoe|STMTEQ|BRIDGE_TYPE|BINDERS|TYPECONST|"
                                   r"PKCHECK|HYPS ))", "", x) for x in meta_now)
    meta_prev = sorted(re.sub(r"^.*?(?=(HYPCHECK|DEEPCHECK|ALLBMOR|COE instCoe|STMTEQ|BRIDGE_TYPE|BINDERS|TYPECONST|"
                                    r"PKCHECK|HYPS ))", "", x.strip())
                       for x in read(os.path.join(inp, "m7e_hypcheck.txt")).splitlines() if x.strip())
    res["g_regression"] = {"n_print_axioms_now": len(now), "all_standard": all(set(v) <= STD for v in now.values()),
                           "nonstandard": {k: v for k, v in now.items() if not set(v) <= STD},
                           "n_compared_with_m7e": len(common),
                           "differs_from_m7e": [k for k in common if now[k] != prev_ax[k]],
                           "n_meta_now": len(meta_now), "n_meta_m7e": len(meta_prev),
                           "meta_identical_to_m7e": meta_now == meta_prev and len(meta_now) > 0,
                           "meta_only_now": sorted(set(meta_now) - set(meta_prev))[:20],
                           "meta_only_m7e": sorted(set(meta_prev) - set(meta_now))[:20]}
    g = res["g_regression"]
    crit["g_regression"] = (len(now) > 0 and g["all_standard"] and g["n_compared_with_m7e"] > 0
                            and not g["differs_from_m7e"] and g["meta_identical_to_m7e"])
    # (h) record protocol
    env = read(os.path.join(inp, "env.txt"))
    endh = read(os.path.join(inp, "sources_sha256_end.txt"))
    start_tree = sha_lines(env.split("--- sha256 (source tree at record start)")[-1].split("--- end source tree")[0],
                           lean_only=False) if "--- sha256 (source tree at record start)" in env else {}
    end_tree = sha_lines(endh, lean_only=False)
    pre_sha = read(os.path.join(inp, "prereg_sha256.txt")).split(" ")[0]
    pre_now = sha_file(os.path.join(inp, "prereg.md")) if os.path.exists(os.path.join(inp, "prereg.md")) else ""
    madd = re.search(r"prereg_addendum\.md sha256 at record start: ([0-9a-f]{64}|absent)", env)
    add_end = re.search(r"prereg_addendum\.md sha256 at record end: ([0-9a-f]{64}|absent)", endh)
    res["h_protocol"] = {"n_tree_start": len(start_tree), "n_tree_end": len(end_tree),
                         "tree_identical": start_tree == end_tree and len(start_tree) > 0,
                         "new_files": sorted(set(end_tree) - set(start_tree)),
                         "removed_files": sorted(set(start_tree) - set(end_tree)),
                         "changed_files": sorted(k for k in set(start_tree) & set(end_tree)
                                                 if start_tree[k] != end_tree[k]),
                         "prereg_sha_ok": pre_sha == pre_now and len(pre_sha) == 64,
                         "addendum_start": madd.group(1) if madd else None,
                         "addendum_end": add_end.group(1) if add_end else None}
    h = res["h_protocol"]
    crit["h_protocol"] = (h["tree_identical"] and h["prereg_sha_ok"] and h["addendum_start"] is not None
                          and h["addendum_start"] == h["addendum_end"])
    res["criteria"] = crit
    return res


def cmd_metrics(argv):
    run, orig, lean, rc, seed, build_s, total_s = argv[:7]
    inp = run
    neg = None
    if "--inputs" in argv:
        inp = argv[argv.index("--inputs") + 1]
    if "--negtest-summary" in argv:
        neg = argv[argv.index("--negtest-summary") + 1]
    if inp == run:
        os.makedirs(os.path.join(run, "diffs"), exist_ok=True)
    res = compute(run, inp, orig, lean, rc, seed, build_s, total_s)
    if neg is not None:
        s = json.load(open(neg, encoding="utf-8")) if os.path.exists(neg) else {}
        res["i_negative_test"] = s
        res["criteria"]["i_negative_test"] = bool(s.get("all_pass"))
    res["all_success_criteria"] = all(res["criteria"].values())
    json.dump(res, open(os.path.join(inp, "metrics.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(json.dumps(res["criteria"], indent=1))
    print("all_success_criteria", res["all_success_criteria"])
    return 0 if res["all_success_criteria"] else 1


INPUTS = ["build_log.txt", "hypcheck.txt", "decl_dump_before.txt", "decl_dump_after.txt", "decl_signatures_before.txt",
          "decl_signatures_after.txt", "final_check.txt", "m7e_print_axioms.txt", "m7e_hypcheck.txt", "env.txt",
          "sources_sha256_end.txt", "prereg_sha256.txt", "prereg.md"]


def cmd_negtest(run, orig, lean, out):
    """Each case is a fresh directory (an existing one is an error: nothing is deleted). Only N2 needs a modified
    source tree; its copy goes to the big-file path next to <orig> (outside MEGA), the others read <lean>."""
    os.makedirs(out, exist_ok=True)
    srcs = {}

    def mk(case):
        d = os.path.join(out, case)
        os.makedirs(d)  # raises if it exists
        for f in INPUTS:
            if os.path.exists(os.path.join(run, f)):
                shutil.copy(os.path.join(run, f), os.path.join(d, f))
        srcs[d] = lean
        return d

    def mk_src(d, case):
        s = os.path.join(os.path.dirname(orig), "negtest_src",
                         os.path.basename(os.path.normpath(run)) + "_" + os.path.basename(os.path.normpath(out)) + "_" + case)
        os.makedirs(s)  # raises if it exists
        shutil.copy(os.path.join(lean, ROOT_FILE), os.path.join(s, ROOT_FILE))
        shutil.copytree(os.path.join(lean, "Goldbach"), os.path.join(s, "Goldbach"))
        srcs[d] = s
        return s

    def sub(d, f, old, new, count=1):
        p = os.path.join(d, f)
        t = read(p)
        assert old in t, (f, old)
        open(p, "w", encoding="utf-8", newline="\n").write(t.replace(old, new, count))

    cases = {}
    # P
    cases["P"] = (mk("P"), None)
    # N1 main name type hash
    d = mk("N1")
    t = read(os.path.join(d, "decl_dump_after.txt")).splitlines()
    t = [(" ".join(x.split(" ")[:2] + ["999" + x.split(" ")[2]] + x.split(" ")[3:])
          if x.startswith("Goldbach.TheoremA_used ") else x) for x in t]
    open(os.path.join(d, "decl_dump_after.txt"), "w", encoding="utf-8", newline="\n").write("\n".join(t) + "\n")
    # a changed main-name line is also a dump difference outside the allowed modules: (d) and (e) both false
    cases["N1"] = (d, ("d_main_names", "e_decl_dump"))
    # N2 code token in a D file
    d = mk("N2")
    s = mk_src(d, "N2")
    sub(s, "Goldbach/TheoremA.lean", "def X0_A : ℕ := 4 * 10 ^ 18", "def X0_A : ℕ := 4 * 10 ^ 17")
    cases["N2"] = (d, "c_comment_only")
    # N3 extra axiom for Final
    d = mk("N3")
    sub(d, "final_check.txt", "'Goldbach.Final.final_theoremA' depends on axioms: [",
        "'Goldbach.Final.final_theoremA' depends on axioms: [sorryAx, ")
    cases["N3"] = (d, "f_final")
    # N4 dump difference in a module outside the allowed set
    d = mk("N4")
    t = read(os.path.join(d, "decl_dump_after.txt")).splitlines()
    k = next(i for i, x in enumerate(t) if x.endswith(" Goldbach.Analytic.VarP4a3"))
    p = t[k].split(" ")
    p[3] = "1" + p[3]
    t[k] = " ".join(p)
    open(os.path.join(d, "decl_dump_after.txt"), "w", encoding="utf-8", newline="\n").write("\n".join(t) + "\n")
    cases["N4"] = (d, "e_decl_dump")
    # N5 new file in the end tree
    d = mk("N5")
    with open(os.path.join(d, "sources_sha256_end.txt"), "a", encoding="utf-8", newline="\n") as f:
        f.write("0" * 64 + " *code/lean/Goldbach/Analytic/Injected.lean\n")
    cases["N5"] = (d, "h_protocol")
    # N6 changed source sha in the end tree
    d = mk("N6")
    t = read(os.path.join(d, "sources_sha256_end.txt")).splitlines()
    k = next(i for i, x in enumerate(t) if x.endswith("*code/lean/Goldbach/TheoremA.lean"))
    t[k] = "f" * 64 + t[k][64:]
    open(os.path.join(d, "sources_sha256_end.txt"), "w", encoding="utf-8", newline="\n").write("\n".join(t) + "\n")
    cases["N6"] = (d, "h_protocol")
    # N7 prereg changed
    d = mk("N7")
    with open(os.path.join(d, "prereg.md"), "a", encoding="utf-8", newline="\n") as f:
        f.write("\n(edited after the fact)\n")
    cases["N7"] = (d, "h_protocol")
    # N8 M7e meta line differs
    d = mk("N8")
    sub(d, "hypcheck.txt", "PKCHECK Goldbach.Analytic.LowOrder.theoremA_used_holds found=true pk=false",
        "PKCHECK Goldbach.Analytic.LowOrder.theoremA_used_holds found=true pk=true")
    cases["N8"] = (d, "g_regression")
    # N9 Final type mentions TheoremA_used
    d = mk("N9")
    t = read(os.path.join(d, "final_check.txt"))
    t = re.sub(r"(FINALCONSTS Goldbach\.Final\.final_theoremA \[)", r"\1Goldbach.TheoremA_used, ", t, count=1)
    open(os.path.join(d, "final_check.txt"), "w", encoding="utf-8", newline="\n").write(t)
    cases["N9"] = (d, "f_final")
    summary = {"cases": {}}
    for c, (d, target) in cases.items():
        r = compute(run, d, orig, srcs[d], 0, 0, 0, 0)
        cr = r["criteria"]
        json.dump(r, open(os.path.join(d, "metrics.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
        if target is None:
            ok = all(cr.values())
        else:
            tg = (target,) if isinstance(target, str) else target
            ok = all(cr[t] is False for t in tg) and all(v for k, v in cr.items() if k not in tg)
        summary["cases"][c] = {"target": target, "criteria": cr, "pass": ok, "source_dir": srcs[d].replace("\\", "/")}
    summary["n_cases"] = len(cases)
    summary["n_pass"] = sum(1 for v in summary["cases"].values() if v["pass"])
    summary["all_pass"] = summary["n_pass"] == summary["n_cases"]
    json.dump(summary, open(os.path.join(out, "negative_test_summary.json"), "w", encoding="utf-8"), indent=1)
    for c, v in summary["cases"].items():
        print(c, v["target"], "pass" if v["pass"] else "FAIL", {k: x for k, x in v["criteria"].items() if not x})
    print("negative test", summary["n_pass"], "/", summary["n_cases"])
    return 0 if summary["all_pass"] else 1


def main():
    cmd = sys.argv[1]
    if cmd == "cmp_m7e":
        return cmd_cmp_m7e(*sys.argv[2:5])
    if cmd == "comments":
        return cmd_comments(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
    if cmd == "metrics":
        return cmd_metrics(sys.argv[2:])
    if cmd == "negtest":
        return cmd_negtest(*sys.argv[2:6])
    print("unknown command", cmd)
    return 2


if __name__ == "__main__":
    sys.exit(main())
