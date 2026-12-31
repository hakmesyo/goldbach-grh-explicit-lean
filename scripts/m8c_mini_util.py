"""Phase 5 M8c-mini helpers and metrics (results/faz5_M8c_mini/<STAMP>/prereg.md).

Doc-string corrections in Goldbach/Statement.lean and Goldbach/StatementBridge.lean (<internal> 20261130-0930 T4).

Subcommands
  mkfp <old Statement.lean> <new Statement.lean> <snippet.lean> <outdir>
      Writes fp_old.lean (old text + snippet + `#m8cmini_fp here`), fp_new.lean (same with the new text),
      fp_neg.lean (new text with "22 / 5" -> "21 / 5" + snippet; negative control of the fingerprint),
      fp_mod.lean (`import Goldbach.Statement` + snippet + `#m8cmini_fp Goldbach.Statement`) and mkfp.json.
  metrics <run_dir> <big_out_dir> <project_root>
      Reads the run files and writes metrics.json; exit 0 iff all_success_criteria.
"""
import hashlib
import json
import os
import re
import sys

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
M8C_RUN = "results/faz5_M8c/20261129-234328"
M8B_RUN = "results/faz5_M8b/20261129-213746"
EDITED = ["code/lean/Goldbach/Statement.lean", "code/lean/Goldbach/StatementBridge.lean"]
OLD_COPY_SHA = {"Statement.lean": "ef96b933b9d447adf551f497c60d12b2e0a9fc0d779b67af9e97d968262e6fa5",
                "StatementBridge.lean": "60cd42fe8da1c03968285078269e2ef1fd1e991b42e842bd971b449ce9d32784"}
CRITERIA = ["a_prereg_sha", "b_old_olean_start", "c_sources_vs_m8c", "d_forbidden_tokens", "e_builds",
            "f_comment_only_source_diff", "g_fingerprint_equal", "h_fingerprint_negctrl",
            "i_bridge_typeconst_axioms", "j_statement_closure", "k_leanchecker", "l_boxsharp_unchanged",
            "m_new_oleans_rebuilt", "n_old_olean_end", "o_build_diff_scope", "p_sources_start_eq_end"]
FORBIDDEN = r"\b(sorry|admit|native_decide|axiom|skipKernelTC)\b|\bdebug\."
NEW_MOD_FILES = ("Goldbach/Statement.", "Goldbach/StatementBridge.")


def read(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read()


def readj(p):
    with open(p, encoding="utf-8") as f:
        return json.load(f)


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def hashes(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+?)\s*$", line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


# ---------------------------------------------------------------- Lean lexer (comments removed)
def lean_tokens(src):
    """Token list of a Lean source with every comment removed: line comments `--`, block comments `/- -/`
    (nested), doc comments `/-- -/` and module docs `/-! -/`. String literals and char literals are kept as single
    tokens. Whitespace separates tokens and is otherwise dropped."""
    toks, i, n, cur = [], 0, len(src), []

    def flush():
        if cur:
            toks.append("".join(cur))
            cur.clear()
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            flush()
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src.startswith("/-", i):
            flush()
            depth, i = 1, i + 2
            while i < n and depth > 0:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif c == '"':
            flush()
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            toks.append(src[i:j + 1])
            i = j + 1
        elif c.isspace():
            flush()
            i += 1
        else:
            cur.append(c)
            i += 1
    flush()
    return toks


# ---------------------------------------------------------------- mkfp
def mkfp(old_p, new_p, snip_p, outdir):
    os.makedirs(outdir, exist_ok=True)
    old, new, snip = read(old_p), read(new_p), read(snip_p)
    neg = new.replace("22 / 5", "21 / 5")
    files = {
        "fp_old.lean": old + "\n" + snip + "\n#m8cmini_fp here\n",
        "fp_new.lean": new + "\n" + snip + "\n#m8cmini_fp here\n",
        "fp_neg.lean": neg + "\n" + snip + "\n#m8cmini_fp here\n",
        "fp_mod.lean": "import Goldbach.Statement\n" + snip + "\n#m8cmini_fp Goldbach.Statement\n",
    }
    for k, v in files.items():
        with open(os.path.join(outdir, k), "w", encoding="utf-8", newline="\n") as f:
            f.write(v)
    info = {"old": old_p, "new": new_p, "snippet": snip_p, "old_sha256": sha_file(old_p),
            "new_sha256": sha_file(new_p), "snippet_sha256": sha_file(snip_p),
            "neg_replacements_22_5": new.count("22 / 5"),
            "files_sha256": {k: sha_text(v) for k, v in files.items()}}
    with open(os.path.join(outdir, "mkfp.json"), "w", encoding="utf-8") as f:
        json.dump(info, f, indent=1)
    print("M8CMINI_MKFP " + json.dumps({"neg_replacements_22_5": info["neg_replacements_22_5"]}))


# ---------------------------------------------------------------- metrics helpers
def calls(run):
    d = {}
    p = os.path.join(run, "calls.txt")
    if os.path.exists(p):
        for line in read(p).splitlines():
            parts = line.split()
            if len(parts) >= 4:
                d[parts[0]] = {"exit": int(parts[1]), "seconds": int(parts[2]), "stderr_bytes": int(parts[3])}
    return d


def out(big, tag, ext="out"):
    p = os.path.join(big, tag + "." + ext)
    return read(p) if os.path.exists(p) else None


def err_lines(text):
    return [ln for ln in (text or "").splitlines()
            if re.search(r"^\s*error[:(]|:\d+:\d+: error[:(]", ln)]


def fp_parse(text):
    fp, pp, count = {}, {}, None
    for ln in (text or "").splitlines():
        r = ln.split("\t")
        if r[0] == "M8CMINI_FP" and len(r) >= 6:
            fp[r[1]] = "\t".join(r[2:])
        elif r[0] == "M8CMINI_PP" and len(r) >= 4:
            pp[r[1] + "/" + r[2]] = "\t".join(r[3:])
        elif r[0] == "M8CMINI_FP_COUNT" and len(r) >= 3:
            count = int(r[2])
    return fp, pp, count


def is_root(path):
    return re.match(r"^\./(lib/lean|ir)/Goldbach\.[^/]+$", path) is not None


def is_new(path):
    return any(("/" + x) in path for x in NEW_MOD_FILES) and re.match(r"^\./(lib/lean|ir)/Goldbach/", path)


def is_boxsharp(path):
    return "/Goldbach/BoxSharpParams." in path


def tree_split(d):
    return ({p: h for p, h in d.items() if not p.startswith("paper/")},
            {p: h for p, h in d.items() if p.startswith("paper/")})


# ---------------------------------------------------------------- metrics
def metrics(run, big, root):
    c = calls(run)
    crit, M = {}, {}
    m8c = os.path.join(root, M8C_RUN)
    # a
    pc = os.path.join(run, "prereg_check.txt")
    M["prereg_check"] = read(pc).strip() if os.path.exists(pc) else "missing"
    crit["a_prereg_sha"] = M["prereg_check"].startswith("ok")
    # b, n
    for lab, key in (("start", "b_old_olean_start"), ("end", "n_old_olean_end")):
        p = os.path.join(run, "olean_compare_%s.json" % lab)
        oc = readj(p) if os.path.exists(p) else {}
        M["olean_compare_" + lab] = {k: oc.get(k) for k in (
            "n_old_olean", "n_old_olean_equal", "old_olean_missing", "old_olean_differ", "old_olean_all_equal",
            "n_files_new", "other_nonroot_files_differ_or_missing", "root_files_changed")}
        crit[key] = bool(oc.get("old_olean_all_equal")) and oc.get("n_old_olean") == 128 \
            and oc.get("n_old_olean_equal") == 128
    # c: M8c end source list vs start (paper/ paths: information only)
    s_m8c = hashes(os.path.join(m8c, "sources_sha256_end.txt"))
    s_start = hashes(os.path.join(run, "sources_sha256_start.txt"))
    s_end = hashes(os.path.join(run, "sources_sha256_end.txt"))
    m8c_code, m8c_paper = tree_split(s_m8c)
    st_code, st_paper = tree_split(s_start)
    en_code, en_paper = tree_split(s_end)
    differ = sorted(p for p in m8c_code if st_code.get(p) != m8c_code[p])
    added = sorted(p for p in st_code if p not in m8c_code)
    M["sources_vs_m8c"] = {"n_m8c_paths": len(s_m8c), "n_m8c_non_paper": len(m8c_code),
                           "non_paper_differ_or_missing": differ, "paths_added_at_start": added,
                           "paper_paths_differ_info": sorted(p for p in m8c_paper if st_paper.get(p) != m8c_paper[p])}
    crit["c_sources_vs_m8c"] = (len(m8c_code) > 0 and "code/lean/Goldbach/Statement.lean" in differ
                                and set(differ) <= set(EDITED))
    # d
    toks = {}
    for f in EDITED:
        fp_ = os.path.join(root, f)
        src = " ".join(lean_tokens(read(fp_))) if os.path.exists(fp_) else None
        toks[f] = len(re.findall(FORBIDDEN, src)) if src is not None else -1
    M["forbidden_tokens"] = toks
    crit["d_forbidden_tokens"] = all(v == 0 for v in toks.values())
    # e
    btags = ["build_Statement", "build_StatementBridge", "build_BoxSharpParams", "build_root",
             "elab_Statement", "elab_StatementBridge"]
    be = {}
    for t in btags:
        o = (out(big, t) or "") + "\n" + (out(big, t, "err") or "")
        be[t] = {"exit": c.get(t, {}).get("exit"), "seconds": c.get(t, {}).get("seconds"),
                 "error_lines": len(err_lines(o)), "sorry_warnings": o.count("declaration uses 'sorry'"),
                 "built_lines": re.findall(r"Built (Goldbach[\w.]*)", o)}
    M["builds"] = be
    crit["e_builds"] = all(v["exit"] == 0 and v["error_lines"] == 0 and v["sorry_warnings"] == 0 for v in be.values())
    # f: comment-only difference of the sources
    fd = {}
    for f in EDITED:
        base = os.path.basename(f)
        oldp = os.path.join(big, "..", "old_" + base)
        newp = os.path.join(root, f)
        if os.path.exists(oldp) and os.path.exists(newp):
            to, tn = lean_tokens(read(oldp)), lean_tokens(read(newp))
            fd[f] = {"old_copy_sha256": sha_file(oldp),
                     "old_copy_sha_equals_expected_info": sha_file(oldp) == OLD_COPY_SHA[base],
                     "old_copy_sha_equals_m8c_list": sha_file(oldp) == s_m8c.get(f),
                     "new_sha256": sha_file(newp), "n_tokens_old": len(to), "n_tokens_new": len(tn),
                     "tokens_equal": to == tn, "raw_text_equal": read(oldp) == read(newp)}
        else:
            fd[f] = {"missing": True}
    M["comment_only_diff"] = fd
    crit["f_comment_only_source_diff"] = all(
        v.get("old_copy_sha_equals_m8c_list") and v.get("tokens_equal")
        and v.get("n_tokens_old", 0) > 0 for v in fd.values()) and not fd[EDITED[0]].get("raw_text_equal", True)
    # g: fingerprints old copy / new copy / new olean
    fps = {}
    for t in ("fp_old", "fp_new", "fp_mod", "fp_neg"):
        o = out(big, t) or ""
        f_, p_, n_ = fp_parse(o)
        fps[t] = {"fp": f_, "pp": p_, "count": n_, "exit": c.get(t, {}).get("exit"),
                  "error_lines": len(err_lines(o + "\n" + (out(big, t, "err") or "")))}
    M["fingerprint"] = {t: {"exit": v["exit"], "error_lines": v["error_lines"], "count": v["count"],
                            "n_fp_lines": len(v["fp"]), "sha256_fp": sha_text(json.dumps(v["fp"], sort_keys=True)),
                            "sha256_pp": sha_text(json.dumps(v["pp"], sort_keys=True))} for t, v in fps.items()}
    M["fingerprint_names"] = sorted(fps["fp_mod"]["fp"])
    M["pp_mainTheorem_corollary_new_olean"] = fps["fp_mod"]["pp"]
    o, nw, md = fps["fp_old"], fps["fp_new"], fps["fp_mod"]
    keys_ok = all(k in md["fp"] for k in ("Statement.mainTheorem", "Statement.corollary"))
    pp_keys = ["Statement.mainTheorem/type", "Statement.mainTheorem/value", "Statement.corollary/type",
               "Statement.corollary/value"]
    crit["g_fingerprint_equal"] = (all(v["exit"] == 0 and v["error_lines"] == 0 for v in (o, nw, md))
                                   and len(md["fp"]) > 0 and md["count"] == len(md["fp"]) and keys_ok
                                   and o["fp"] == nw["fp"] == md["fp"]
                                   and all(k in md["pp"] for k in pp_keys) and o["pp"] == nw["pp"] == md["pp"])
    M["fingerprint_old_new_mod_equal"] = {"fp": o["fp"] == nw["fp"] == md["fp"], "pp": o["pp"] == nw["pp"] == md["pp"]}
    # h: negative control of the fingerprint (21/5 copy differs exactly in mainTheorem and corollary)
    ng = fps["fp_neg"]
    mk = os.path.join(big, "fp", "mkfp.json")
    nrep = readj(mk).get("neg_replacements_22_5") if os.path.exists(mk) else None
    dnames = sorted(k for k in set(ng["fp"]) | set(nw["fp"]) if ng["fp"].get(k) != nw["fp"].get(k))
    M["fingerprint_negctrl"] = {"replacements": nrep, "exit": ng["exit"], "differing_names": dnames,
                                "pp_value_differs": [k for k in pp_keys if ng["pp"].get(k) != nw["pp"].get(k)]}
    crit["h_fingerprint_negctrl"] = (nrep is not None and nrep >= 1 and ng["exit"] == 0 and ng["error_lines"] == 0
                                     and len(dnames) > 0 and "Statement.mainTheorem" in dnames
                                     and all(re.match(r"^Statement\.(mainTheorem|corollary)(\._proof_\d+)?$", x)
                                             for x in dnames))
    # i, j: checks (code/scripts/m8c_checks.lean, unchanged from M8c)
    ck = out(big, "checks") or ""
    ckl = [ln.split("\t") for ln in ck.splitlines() if ln.startswith("M8C_")]
    tc = {r[1]: r[3] for r in ckl if r[0] == "M8C_TYPECONST"}
    ax = {r[1]: r[2] for r in ckl if r[0] == "M8C_AXIOMS"}

    def axset(n):
        v = ax.get(n)
        return None if v is None else set(x.strip() for x in v.strip("[]").split(",") if x.strip())
    pa = re.findall(r"'(StatementBridge\.\w+)' depends on axioms: \[([^\]]*)\]", ck)
    pax = {a: set(x.strip() for x in b.split(",") if x.strip()) for a, b in pa}
    bridge = ["StatementBridge.mainTheorem_holds", "StatementBridge.corollary_holds"]
    M["bridge"] = {b: {"typeconst": tc.get(b), "collectAxioms": sorted(axset(b) or []),
                       "print_axioms": sorted(pax.get(b, []))} for b in bridge}
    M["checks_exit"] = c.get("checks", {}).get("exit")
    M["checks_error_lines"] = len(err_lines(ck + "\n" + (out(big, "checks", "err") or "")))
    crit["i_bridge_typeconst_axioms"] = (M["checks_exit"] == 0 and M["checks_error_lines"] == 0 and all(
        tc.get(b) == "ok=true" and axset(b) is not None and axset(b) <= STD_AXIOMS and b in pax
        and pax[b] <= STD_AXIOMS for b in bridge))
    cl = {}
    for r in ckl:
        if r[0] == "M8C_STMT_CLOSURE":
            cl[r[1]] = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in r[2:]}
    neg = [r for r in ckl if r[0] == "M8C_NEGCTRL_CLOSURE"]
    negd = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in neg[0][3:]} if neg else {}
    imp = [r[1] for r in ckl if r[0] == "M8C_STMT_IMPORTS"]
    stmt_src = read(os.path.join(root, EDITED[0]))
    imp_lines = [ln.strip() for ln in stmt_src.splitlines() if re.match(r"^import\s", ln)]
    M["statement_closure"] = cl
    M["statement_closure_negctrl"] = negd
    M["statement_imports"] = {"source_import_lines": imp_lines, "module_data_imports": imp[0] if imp else None}
    crit["j_statement_closure"] = (all(k in cl and cl[k].get("goldbach_names") == 0
                                       and cl[k].get("goldbach_modules_other") == 0 for k in ("statement", "full"))
                                   and negd.get("goldbach_names", 0) > 0 and imp_lines == ["import Mathlib"]
                                   and bool(imp) and set(imp[0].split(",")) <= {"Init", "Mathlib"})
    # k: leanchecker + root replay
    lk = {}
    for t, mod in (("lc_Statement", "Goldbach.Statement"), ("lc_StatementBridge", "Goldbach.StatementBridge")):
        so = [ln for ln in (out(big, t) or "").splitlines() if ln.strip()]
        lk[t] = {"exit": c.get(t, {}).get("exit"), "seconds": c.get(t, {}).get("seconds"),
                 "stderr_bytes": c.get(t, {}).get("stderr_bytes"), "stdout": so,
                 "ok": c.get(t, {}).get("exit") == 0 and c.get(t, {}).get("stderr_bytes") == 0
                 and so == ["replaying " + mod]}
    rs = out(big, "rs_root") or ""
    lk["rs_root"] = {"exit": c.get("rs_root", {}).get("exit"), "stderr_bytes": c.get("rs_root", {}).get("stderr_bytes"),
                     "stdout": [ln for ln in rs.splitlines() if ln.strip()],
                     "ok": c.get("rs_root", {}).get("exit") == 0 and c.get("rs_root", {}).get("stderr_bytes") == 0
                     and "M8B_ROOT_OK Goldbach" in rs}
    M["leanchecker"] = lk
    crit["k_leanchecker"] = all(v["ok"] for v in lk.values())
    # l, m, o: build lists vs M8c end
    b_m8c = hashes(os.path.join(m8c, "build_sha256_end.txt"))
    b_end = hashes(os.path.join(run, "build_sha256_end.txt"))
    b_start = hashes(os.path.join(run, "build_sha256_start.txt"))
    bs = sorted(p for p in b_m8c if is_boxsharp(p))
    M["boxsharp_files"] = {p: {"m8c": b_m8c[p], "end": b_end.get(p)} for p in bs}
    crit["l_boxsharp_unchanged"] = len(bs) > 0 and all(b_end.get(p) == b_m8c[p] for p in bs)
    so_, sb_ = "./lib/lean/Goldbach/Statement.olean", "./lib/lean/Goldbach/StatementBridge.olean"
    M["new_oleans"] = {p: {"m8c": b_m8c.get(p), "start": b_start.get(p), "end": b_end.get(p)} for p in (so_, sb_)}
    built_s = "Goldbach.Statement" in be["build_Statement"]["built_lines"]
    built_b = "Goldbach.StatementBridge" in be["build_StatementBridge"]["built_lines"]
    built_r = "Goldbach" in be["build_root"]["built_lines"]
    M["rebuilt_in_record"] = {"Statement": built_s, "StatementBridge": built_b, "root": built_r}
    crit["m_new_oleans_rebuilt"] = (built_s and built_b and built_r and all(
        b_end.get(p) is not None and b_end.get(p) != b_m8c.get(p) for p in (so_, sb_)))
    allp = set(b_m8c) | set(b_end)
    changed = sorted(p for p in allp if b_m8c.get(p) != b_end.get(p))
    out_scope = [p for p in changed if not (is_new(p) or is_root(p))]
    M["build_diff_vs_m8c_end"] = {"n_m8c": len(b_m8c), "n_end": len(b_end), "changed": changed,
                                  "changed_outside_scope": out_scope}
    crit["o_build_diff_scope"] = len(b_end) > 0 and out_scope == []
    # p
    M["sources_start_end"] = {"non_paper_differ": sorted(p for p in set(st_code) | set(en_code)
                                                         if st_code.get(p) != en_code.get(p)),
                              "paper_differ_info": sorted(p for p in set(st_paper) | set(en_paper)
                                                          if st_paper.get(p) != en_paper.get(p)),
                              "n_non_paper": len(st_code)}
    crit["p_sources_start_eq_end"] = len(st_code) > 0 and M["sources_start_end"]["non_paper_differ"] == []
    # info
    M["calls"] = c
    M["new_statement_sha256"] = sha_file(os.path.join(root, EDITED[0]))
    M["new_bridge_sha256"] = sha_file(os.path.join(root, EDITED[1]))
    p = os.path.join(run, "build_sha256_end.txt")
    M["build_list_end_sha256"] = sha_file(p) if os.path.exists(p) else None
    for k in ("start", "end"):
        p = os.path.join(run, "times_%s.txt" % k)
        M["time_" + k] = read(p).strip() if os.path.exists(p) else None
    crit = {k: bool(crit.get(k, False)) for k in CRITERIA}
    res = {"experiment": "faz5_M8c_mini", "criteria": crit, "all_success_criteria": all(crit.values()),
           "criteria_order": CRITERIA, **M}
    with open(os.path.join(run, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1, ensure_ascii=False)
    print("M8CMINI_METRICS all=%s false=%s" % (res["all_success_criteria"], [k for k in CRITERIA if not crit[k]]))
    return 0 if res["all_success_criteria"] else 1


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    cmd = sys.argv[1]
    if cmd == "mkfp":
        mkfp(*sys.argv[2:6])
        sys.exit(0)
    if cmd == "metrics":
        sys.exit(metrics(*sys.argv[2:5]))
    print(__doc__)
    sys.exit(2)


if __name__ == "__main__":
    main()
