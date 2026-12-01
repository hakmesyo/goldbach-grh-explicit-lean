"""Phase 5 M8c helpers and metrics (results/faz5_M8c/<STAMP>/prereg.md).

Subcommands
  mkneg <Statement.lean> <StatementBridge.lean> <outdir>
      Writes P.lean (Statement body + bridge body, unchanged), N1.lean ("22 / 5" -> "21 / 5" in the Statement part),
      N2.lean ("4 * 10 ^ 18" -> "4 * 10 ^ 17" in the Statement part), each with header
      `import Mathlib` / `import Goldbach.Final` (the bridge's `import Goldbach.Statement` is dropped: the Statement
      text is inlined). Writes mkneg.json (replacement counts, first line of the bridge part).
  provenance <packages_dir> <ltar_dir> <out_tsv> <summary_json>
      sha256 of every .olean under <packages_dir>/*/.lake/build (TSV: package, relpath, size, mtime, sha256) and a
      summary (per package: n, bytes, sha256 of the sorted "sha256  relpath" list, mtime range; cache evidence).
  metrics <run_dir> <big_out_dir> <m8b_sources_end> <s11.tex> <project_root>
      Reads the run files and writes metrics.json; exit 0 iff all_success_criteria.
"""
import hashlib
import json
import os
import re
import sys
import time

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NEW_MODULES = ["Goldbach.Statement", "Goldbach.StatementBridge", "Goldbach.BoxSharpParams"]
NEW_FILES = ["code/lean/Goldbach/Statement.lean", "code/lean/Goldbach/StatementBridge.lean",
             "code/lean/Goldbach/BoxSharpParams.lean"]
PROXY_ABSENT = ["Goldbach.D1_BMOR", "Goldbach.D1_BMOR_imp_D1_used", "Goldbach.TheoremA_final",
                "Goldbach.CorollaryC_final", "Goldbach.theoremA_final_of_used", "Goldbach.corollaryC_final_of_used",
                "Goldbach.Elementary.theoremA_of_propKstar", "Goldbach.TheoremA_statement", "Goldbach.C_A_v11"]
KNOWN_PRESENT = ["Goldbach.Analytic.LowOrder.theoremA_used_holds",
                 "Goldbach.Analytic.LowOrder.propKstar_analytic_holds",
                 "Goldbach.Elementary.theoremA_used_of_propKstar", "Goldbach.D1_used"]
INFO_RELATED = ["Goldbach.Cert.ce_le", "Goldbach.Cert.cLambda_le", "Goldbach.Cert.cLambda_partial",
                "Goldbach.Analytic.L11Hyp", "Goldbach.Analytic.L11_statement_holds"]
BS_EXPECTED = {
    "Goldbach.BoxSharpParams.kapU_eq_kap": "Goldbach.Cert.Box.kapU = Goldbach.Cert.Sharp.kap",
    "Goldbach.BoxSharpParams.lamU_eq_lam": "Goldbach.Cert.Box.lamU = Goldbach.Cert.Sharp.lam",
    "Goldbach.BoxSharpParams.NstarU_eq_Nst": "Goldbach.Cert.Box.NstarU = Goldbach.Cert.Sharp.Nst",
    "Goldbach.BoxSharpParams.kapmU_eq_kapm": "Goldbach.Cert.Box.kapmU = Goldbach.Cert.Sharp.kapm",
    "Goldbach.BoxSharpParams.cbarU_eq_cbar": "Goldbach.Cert.Box.cbarU = Goldbach.Cert.Sharp.cbar",
}
CRITERIA = ["a_prereg_sha", "b_old_olean_start", "c_old_sources_unchanged", "d_new_sources_forbidden_tokens",
            "e_builds", "f_statement_imports", "g_statement_closure", "h_statement_closure_negctrl",
            "i_bridge_typeconst_axioms", "j_bridge_negtest", "k_dependency_closure_csv", "l_paper_only_absent",
            "m_proxy_absent", "n_closure_negctrl", "o_boxsharp", "p_leanchecker_new", "q_leanchecker_negctrl",
            "r_provenance", "s_old_olean_end", "t_sources_start_eq_end"]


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


def hashes(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+?)\s*$", line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


# ---------------------------------------------------------------- mkneg
def split_imports(text):
    lines = text.splitlines(keepends=True)
    body = [ln for ln in lines if not re.match(r"^import\s", ln)]
    return "".join(body)


def mkneg(stmt_p, bridge_p, outdir):
    os.makedirs(outdir, exist_ok=True)
    s_body = split_imports(read(stmt_p))
    b_body = split_imports(read(bridge_p))
    header = "import Mathlib\nimport Goldbach.Final\n"
    variants = {"P": [], "N1": [("22 / 5", "21 / 5")], "N2": [("4 * 10 ^ 18", "4 * 10 ^ 17")]}
    info = {}
    for v, reps in variants.items():
        s = s_body
        counts = {}
        for a, b in reps:
            counts[a] = s.count(a)
            s = s.replace(a, b)
        text = header + s + "\n" + b_body
        bridge_first_line = len((header + s + "\n").splitlines()) + 1
        with open(os.path.join(outdir, v + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        info[v] = {"replacements": counts, "bridge_first_line": bridge_first_line,
                   "n_lines": len(text.splitlines())}
    with open(os.path.join(outdir, "mkneg.json"), "w", encoding="utf-8") as f:
        json.dump(info, f, indent=1)
    print("M8C_MKNEG " + json.dumps(info))


# ---------------------------------------------------------------- provenance
def provenance(pkgdir, ltar_dir, out_tsv, summary_p):
    rows = []
    for pkg in sorted(os.listdir(pkgdir)):
        bdir = os.path.join(pkgdir, pkg, ".lake", "build")
        if not os.path.isdir(bdir):
            continue
        for dp, dn, fn in os.walk(bdir):
            dn.sort()
            for f in sorted(fn):
                if f.endswith(".olean"):
                    p = os.path.join(dp, f)
                    rel = os.path.relpath(p, os.path.join(pkgdir, pkg)).replace("\\", "/")
                    st = os.stat(p)
                    rows.append((pkg, rel, st.st_size, st.st_mtime, sha_file(p)))
    with open(out_tsv, "w", encoding="utf-8", newline="\n") as f:
        f.write("package\trelpath\tsize\tmtime\tsha256\n")
        for r in rows:
            f.write("%s\t%s\t%d\t%s\t%s\n" % (r[0], r[1], r[2], time.strftime("%Y-%m-%d %H:%M:%S",
                                                                             time.localtime(r[3])), r[4]))
    summ = {"packages": {}}
    for pkg in sorted({r[0] for r in rows}):
        rr = [r for r in rows if r[0] == pkg]
        lst = "".join("%s  %s\n" % (r[4], r[1]) for r in sorted(rr, key=lambda r: r[1]))
        summ["packages"][pkg] = {
            "n_olean": len(rr), "bytes": sum(r[2] for r in rr),
            "list_sha256": hashlib.sha256(lst.encode("utf-8")).hexdigest(),
            "mtime_min": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(min(r[3] for r in rr))),
            "mtime_max": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(max(r[3] for r in rr))),
        }
    allst = "".join("%s  %s/%s\n" % (r[4], r[0], r[1]) for r in sorted(rows, key=lambda r: (r[0], r[1])))
    summ["all_packages_list_sha256"] = hashlib.sha256(allst.encode("utf-8")).hexdigest()
    summ["n_olean_all"] = len(rows)
    summ["out_tsv"] = out_tsv
    summ["out_tsv_sha256"] = sha_file(out_tsv)
    summ["out_tsv_bytes"] = os.path.getsize(out_tsv)
    # cache evidence: the Mathlib cache tool (`lake exe cache get`) stores downloaded archives as *.ltar in
    # ~/.cache/mathlib and unpacks them into .lake/build; compare mtimes.
    ev = {"ltar_dir": ltar_dir, "ltar_dir_exists": os.path.isdir(ltar_dir)}
    mrows = [r for r in rows if r[0] == "mathlib"]
    if ev["ltar_dir_exists"] and mrows:
        lt = [os.stat(os.path.join(ltar_dir, f)).st_mtime for f in os.listdir(ltar_dir) if f.endswith(".ltar")]
        ev["n_ltar"] = len(lt)
        if lt:
            lo, hi = min(lt), max(lt)
            ev["ltar_mtime_min"] = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(lo))
            ev["ltar_mtime_max"] = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(hi))
            inside = [r for r in mrows if lo - 60 <= r[3] <= hi + 600]
            ev["n_mathlib_olean_mtime_in_ltar_window_minus60s_plus600s"] = len(inside)
            ev["fraction_in_window"] = len(inside) / len(mrows)
    if ev.get("fraction_in_window", 0) >= 0.99:
        ev["status"] = ("cache (inferred from timestamps): >= 99% of Mathlib .olean files have mtimes within the "
                        "download window of the ~/.cache/mathlib *.ltar archives, as written by `lake exe cache get`; "
                        "no log of the command itself")
    else:
        ev["status"] = "bilinmiyor (unknown)"
    summ["cache_evidence"] = ev
    with open(summary_p, "w", encoding="utf-8") as f:
        json.dump(summ, f, indent=1)
    print("M8C_PROVENANCE n_olean_all=%d mathlib=%s status=%s" % (
        len(rows), summ["packages"].get("mathlib", {}).get("n_olean"), ev["status"][:40]))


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
    """Lean/Lake error lines: 'error: ...', 'error(...)...', '<file>:<l>:<c>: error...'."""
    return [ln for ln in (text or "").splitlines()
            if re.search(r"^\s*error[:(]|:\d+:\d+: error[:(]", ln)]


def strip_comments(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in src.splitlines())


def s11_names(tex):
    """\\texttt names of the rows of Table tab:lean, split into the 'Lean' part and the 'Paper only' part."""
    m = re.search(r"\\begin\{longtable\}(.*?)\\end\{longtable\}", tex, flags=re.S)
    body = m.group(1) if m else ""
    lines = body.splitlines()
    po_idx = next((i for i, ln in enumerate(lines) if "Paper only" in ln), None)
    def names(ls):
        out = []
        for ln in ls:
            code = ln.split("%")[0] if not ln.lstrip().startswith("%") else ""
            for t in re.findall(r"\\texttt\{([^}]*)\}", code):
                n = t.replace("\\_", "_").replace("\\#", "#").split()[0] if t.strip() else ""
                if n:
                    out.append(n)
        return out
    if po_idx is None:
        return names(lines), [], False, 0
    po_rows = []
    for ln in lines[po_idx:]:
        if "\\bottomrule" in ln:
            break
        po_rows.append(ln)
    return names(lines[:po_idx]), names(po_rows), True, len(po_rows)


def match(short, closure_names):
    if short in closure_names:
        return [short]
    suf = "." + short
    return sorted(n for n in closure_names if n.endswith(suf))


# ---------------------------------------------------------------- metrics
def metrics(run, big, m8b_src, s11, root):
    c = calls(run)
    crit, M = {}, {}
    # a
    M["prereg_check"] = read(os.path.join(run, "prereg_check.txt")).strip() if os.path.exists(
        os.path.join(run, "prereg_check.txt")) else "missing"
    crit["a_prereg_sha"] = M["prereg_check"].startswith("ok")
    # b, s
    for lab, key in (("start", "b_old_olean_start"), ("end", "s_old_olean_end")):
        p = os.path.join(run, "olean_compare_%s.json" % lab)
        oc = readj(p) if os.path.exists(p) else {}
        M["olean_compare_" + lab] = {k: oc.get(k) for k in (
            "n_old_olean", "n_old_olean_equal", "old_olean_missing", "old_olean_differ", "old_olean_all_equal",
            "n_files_new", "other_nonroot_files_differ_or_missing", "root_files_changed", "added_files_new_modules",
            "added_files_other")}
        crit[key] = bool(oc.get("old_olean_all_equal")) and oc.get("n_old_olean") == 128
    p = os.path.join(run, "build_sha256_start.txt")
    M["build_list_start_sha256"] = sha_file(p) if os.path.exists(p) else None
    M["build_list_start_identical_to_m8b_end"] = (
        M["build_list_start_sha256"] == "869df27a5da7a86d0a244210020b026b07902d51e91fe669c13f3b59fc52c39a")
    # c: M8b source list vs current start
    old = hashes(m8b_src)
    cur = hashes(os.path.join(run, "sources_sha256_start.txt"))
    diff = sorted(p for p in old if cur.get(p) != old[p])
    root_ok = False
    rootp = os.path.join(run, "root_head128_sha256.txt")
    if os.path.exists(rootp):
        root_ok = read(rootp).split()[0] == old.get("code/lean/Goldbach.lean")
    M["old_sources"] = {"n_m8b_list": len(old), "differ_or_missing": diff,
                        "root_first128_lines_sha_equals_m8b_root": root_ok}
    crit["c_old_sources_unchanged"] = len(old) == 141 and diff == ["code/lean/Goldbach.lean"] and root_ok
    # d
    toks = {}
    for f in NEW_FILES:
        fp = os.path.join(root, f)
        src = strip_comments(read(fp)) if os.path.exists(fp) else ""
        toks[f] = len(re.findall(r"\b(sorry|admit|native_decide|axiom)\b", src)) if src else -1
    M["new_sources_forbidden_tokens"] = toks
    crit["d_new_sources_forbidden_tokens"] = all(v == 0 for v in toks.values())
    # e
    btags = ["build_Statement", "build_StatementBridge", "build_BoxSharpParams", "build_root",
             "elab_Statement", "elab_StatementBridge", "elab_BoxSharpParams"]
    be = {}
    for t in btags:
        o = (out(big, t) or "") + "\n" + (out(big, t, "err") or "")
        be[t] = {"exit": c.get(t, {}).get("exit"), "error_lines": len(err_lines(o)),
                 "sorry_warnings": o.count("declaration uses 'sorry'"),
                 "built_lines": len(re.findall(r"Built Goldbach", o))}
    M["builds"] = be
    crit["e_builds"] = all(v["exit"] == 0 and v["error_lines"] == 0 and v["sorry_warnings"] == 0 for v in be.values())
    # checks.txt
    ck = out(big, "checks") or ""
    ckl = [ln.split("\t") for ln in ck.splitlines() if ln.startswith("M8C_")]
    M["checks_exit"] = c.get("checks", {}).get("exit")
    M["checks_error_lines"] = len(err_lines(ck))
    # f
    imp = [r[1] for r in ckl if r[0] == "M8C_STMT_IMPORTS"]
    sp = os.path.join(root, NEW_FILES[0])
    stmt_src = read(sp) if os.path.exists(sp) else ""
    imp_lines = [ln.strip() for ln in stmt_src.splitlines() if re.match(r"^import\s", ln)]
    imp_set = set(imp[0].split(",")) if imp else set()
    M["statement_imports"] = {"source_import_lines": imp_lines, "module_data_imports": imp[0] if imp else None}
    crit["f_statement_imports"] = imp_lines == ["import Mathlib"] and bool(imp_set) and imp_set <= {"Init", "Mathlib"}
    # g, h
    cl = {}
    for r in ckl:
        if r[0] == "M8C_STMT_CLOSURE":
            cl[r[1]] = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in r[2:]}
    M["statement_consts"] = [r[1] for r in ckl if r[0] == "M8C_STMT_CONST"]
    M["statement_closure"] = cl
    M["statement_closure_bad"] = ["\t".join(r[1:]) for r in ckl if r[0] == "M8C_STMT_CLOSURE_BAD"]
    crit["g_statement_closure"] = (
        M["checks_exit"] == 0 and set(cl) == {"statement", "full"} and len(M["statement_consts"]) > 0
        and all(v.get("size", 0) > 0 and v.get("goldbach_names") == 0 and v.get("goldbach_modules_other") == 0
                for v in cl.values()) and not M["statement_closure_bad"])
    neg = [r for r in ckl if r[0] == "M8C_NEGCTRL_CLOSURE"]
    negd = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in neg[0][3:]} if neg else {}
    M["statement_closure_negctrl"] = negd
    crit["h_statement_closure_negctrl"] = negd.get("goldbach_names", 0) > 0 and negd.get("goldbach_modules_other", 0) > 0
    # i
    ax = {r[1]: r[2] for r in ckl if r[0] == "M8C_AXIOMS"}
    def axset(n):
        s = ax.get(n)
        if s is None:
            return None
        s = s.strip("[]").strip()
        return set(x.strip() for x in s.split(",")) if s else set()
    tc = {r[1]: r[3] for r in ckl if r[0] == "M8C_TYPECONST"}
    pa = re.findall(r"'(StatementBridge\.\w+)' depends on axioms: \[([^\]]*)\]", ck)
    M["bridge_axioms"] = {n: sorted(axset(n) or []) for n in ("StatementBridge.mainTheorem_holds",
                                                             "StatementBridge.corollary_holds")}
    M["bridge_print_axioms"] = {a: sorted(x.strip() for x in b.split(",")) for a, b in pa}
    M["bridge_typeconst"] = tc
    crit["i_bridge_typeconst_axioms"] = (
        all(axset(n) is not None and axset(n) <= STD_AXIOMS for n in M["bridge_axioms"])
        and len(M["bridge_print_axioms"]) == 2
        and all(set(v) <= STD_AXIOMS for v in M["bridge_print_axioms"].values())
        and tc.get("StatementBridge.mainTheorem_holds") == "ok=true"
        and tc.get("StatementBridge.corollary_holds") == "ok=true")
    # j
    mk = readj(os.path.join(big, "neg", "mkneg.json")) if os.path.exists(os.path.join(big, "neg", "mkneg.json")) else {}
    nj = {}
    for v in ("P", "N1", "N2"):
        o = (out(big, "neg_" + v) or "") + "\n" + (out(big, "neg_" + v, "err") or "")
        el = err_lines(o)
        first = mk.get(v, {}).get("bridge_first_line", 10 ** 9)
        lines_no = [int(m.group(1)) for m in (re.search(r"\.lean:(\d+):\d+: error", ln) for ln in el) if m]
        nj[v] = {"exit": c.get("neg_" + v, {}).get("exit"), "n_error_lines": len(el),
                 "error_line_numbers": lines_no, "bridge_first_line": first,
                 "all_errors_in_bridge_part": bool(lines_no) and all(n >= first for n in lines_no),
                 "replacements": mk.get(v, {}).get("replacements"),
                 "first_error_text": el[:3]}
    M["bridge_negtest"] = nj
    crit["j_bridge_negtest"] = (
        nj["P"]["exit"] == 0 and nj["P"]["n_error_lines"] == 0
        and all(nj[v]["exit"] not in (0, None) and nj[v]["n_error_lines"] > 0 and nj[v]["all_errors_in_bridge_part"]
                and all(cnt >= 1 for cnt in (nj[v]["replacements"] or {"x": 0}).values()) for v in ("N1", "N2")))
    # k
    ft = [r for r in ckl if r[0] == "M8C_FT_CONST"]
    fts = [r for r in ckl if r[0] == "M8C_FT_SIZE"]
    fcs = [r for r in ckl if r[0] == "M8C_FC_SIZE"]
    names = set(r[3] for r in ft)
    bymod = {}
    for r in ft:
        d = bymod.setdefault(r[1], {})
        d[r[2]] = d.get(r[2], 0) + 1
    with open(os.path.join(run, "closure_final_theoremA_consts.csv"), "w", encoding="utf-8", newline="\n") as f:
        f.write("module,kind,name\n")
        for r in ft:
            f.write('%s,%s,"%s"\n' % (r[1], r[2], r[3].replace('"', '""')))
    kinds = sorted({k for d in bymod.values() for k in d})
    with open(os.path.join(run, "closure_final_theoremA_by_module.csv"), "w", encoding="utf-8", newline="\n") as f:
        f.write("module,total," + ",".join(kinds) + "\n")
        for mname in sorted(bymod):
            d = bymod[mname]
            f.write("%s,%d,%s\n" % (mname, sum(d.values()), ",".join(str(d.get(k, 0)) for k in kinds)))
    sz = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in fts[0][2:]} if fts else {}
    M["closure_final_theoremA"] = {"size": sz.get("size"), "goldbach_module_consts": sz.get("goldbach_module_consts"),
                                   "mathlib_consts": sz.get("mathlib_consts"), "n_modules": len(bymod),
                                   "csv_rows": len(ft)}
    M["closure_final_corollaryC"] = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in fcs[0][2:]} if fcs else {}
    crit["k_dependency_closure_csv"] = (len(ft) > 0 and sz.get("goldbach_module_consts") == len(ft)
                                        and "Goldbach.Final.final_theoremA" in names)
    # l
    tex = read(s11)
    sn = s11_names(tex)
    lean_names, po_names, found_po = sn[0], sn[1], sn[2]
    n_po_rows = sn[3] if len(sn) > 3 else 0
    po_hits = {n: match(n, names) for n in po_names}
    M["paper_only"] = {"table_found_paper_only_block": found_po, "n_rows_in_block_incl_header": n_po_rows,
                       "names_in_paper_only_or_script_rows": po_names,
                       "hits": {k: v for k, v in po_hits.items() if v}}
    M["s11_lean_rows_names_in_closure"] = {n: bool(match(n, names)) for n in sorted(set(lean_names))}
    crit["l_paper_only_absent"] = found_po and all(not v for v in po_hits.values())
    # m, n
    M["proxy_absent"] = {n: (n in names) for n in PROXY_ABSENT}
    crit["m_proxy_absent"] = not any(M["proxy_absent"].values())
    M["known_present"] = {n: (n in names) for n in KNOWN_PRESENT}
    M["s11_matcher_negctrl"] = {n: bool(match(n.split(".")[-1], names)) for n in KNOWN_PRESENT}
    crit["n_closure_negctrl"] = all(M["known_present"].values()) and all(M["s11_matcher_negctrl"].values())
    M["info_related_names_in_closure"] = {n: (n in names) for n in INFO_RELATED}
    M["info_D1_BMOR_aux_proofs_in_closure"] = sorted(n for n in names if n.startswith("Goldbach.D1_BMOR."))
    # o
    bst = {r[1]: r[2] for r in ckl if r[0] == "M8C_BS_TYPE"}
    M["boxsharp"] = {n: {"type": bst.get(n), "axioms": sorted(axset(n) or [])} for n in BS_EXPECTED}
    crit["o_boxsharp"] = all(bst.get(n) == t and axset(n) is not None and axset(n) <= STD_AXIOMS
                             for n, t in BS_EXPECTED.items())
    # p
    lcd = {}
    for mod in NEW_MODULES:
        t = "lc_" + mod.split(".")[-1]
        o = [ln for ln in (out(big, t) or "").splitlines() if ln.strip()]
        lcd[mod] = {"exit": c.get(t, {}).get("exit"), "stderr_bytes": c.get(t, {}).get("stderr_bytes"),
                    "stdout": o, "seconds": c.get(t, {}).get("seconds")}
    o = [ln for ln in (out(big, "rs_root") or "").splitlines() if ln.strip()]
    lcd["Goldbach (root, m8b_root_replay)"] = {"exit": c.get("rs_root", {}).get("exit"),
                                               "stderr_bytes": c.get("rs_root", {}).get("stderr_bytes"), "stdout": o,
                                               "seconds": c.get("rs_root", {}).get("seconds")}
    M["leanchecker_new"] = lcd
    crit["p_leanchecker_new"] = (
        all(lcd[m]["exit"] == 0 and lcd[m]["stderr_bytes"] == 0 and lcd[m]["stdout"] == ["replaying " + m]
            for m in NEW_MODULES)
        and lcd["Goldbach (root, m8b_root_replay)"]["exit"] == 0
        and lcd["Goldbach (root, m8b_root_replay)"]["stderr_bytes"] == 0
        and "M8B_ROOT_OK Goldbach" in o)
    # q
    tq = {}
    for t in ("toy_build", "toy_lc_Bad", "toy_rs_Bad", "toy_lc_Good", "toy_rs_Good", "toy_noskip"):
        tq[t] = {"exit": c.get(t, {}).get("exit"), "stderr_bytes": c.get(t, {}).get("stderr_bytes"),
                 "stderr": (out(big, t, "err") or "").strip().splitlines()[:6],
                 "stdout_tail": (out(big, t) or "").strip().splitlines()[-4:]}
    M["leanchecker_negctrl"] = tq
    def bad_ok(t):
        return tq[t]["exit"] not in (0, None) and (tq[t]["stderr_bytes"] or 0) > 0 and any(
            "declaration type mismatch" in ln for ln in tq[t]["stderr"])
    crit["q_leanchecker_negctrl"] = (
        tq["toy_build"]["exit"] == 0 and bad_ok("toy_lc_Bad") and bad_ok("toy_rs_Bad")
        and tq["toy_lc_Good"]["exit"] == 0 and tq["toy_lc_Good"]["stderr_bytes"] == 0
        and tq["toy_rs_Good"]["exit"] == 0 and tq["toy_rs_Good"]["stderr_bytes"] == 0
        and tq["toy_noskip"]["exit"] not in (0, None))
    # r
    pp = os.path.join(run, "provenance_summary.json")
    pv = readj(pp) if os.path.exists(pp) else {}
    M["provenance"] = {"mathlib": pv.get("packages", {}).get("mathlib"), "n_olean_all": pv.get("n_olean_all"),
                       "all_packages_list_sha256": pv.get("all_packages_list_sha256"),
                       "packages": {k: {"n_olean": v["n_olean"], "list_sha256": v["list_sha256"]}
                                    for k, v in pv.get("packages", {}).items()},
                       "cache_evidence": pv.get("cache_evidence"), "out_tsv": pv.get("out_tsv"),
                       "out_tsv_sha256": pv.get("out_tsv_sha256")}
    crit["r_provenance"] = (c.get("provenance", {}).get("exit") == 0
                            and (pv.get("packages", {}).get("mathlib", {}).get("n_olean") or 0) > 0
                            and bool(pv.get("cache_evidence", {}).get("status")))
    # t
    s0 = hashes(os.path.join(run, "sources_sha256_start.txt"))
    s1p = os.path.join(run, "sources_sha256_end.txt")
    s1 = hashes(s1p) if os.path.exists(s1p) else {}
    M["sources"] = {"n_start": len(s0), "n_end": len(s1), "equal": s0 == s1 and len(s0) > 0}
    crit["t_sources_start_eq_end"] = M["sources"]["equal"]
    # info
    mp = os.path.join(run, "peak_memory.csv.summary.json")
    if os.path.exists(mp):
        try:
            M["info_peak_memory"] = json.loads(read(mp).encode("utf-8").decode("utf-8-sig"))
        except Exception as e:  # noqa
            M["info_peak_memory"] = "unreadable: %s" % e
    M["info_seconds"] = {k: v["seconds"] for k, v in c.items()}
    res = {"experiment": "faz5_M8c", "run_dir": run, "criteria": {k: bool(crit.get(k)) for k in CRITERIA}}
    res["all_success_criteria"] = all(res["criteria"].values())
    res["criteria_keys_match_prereg_list"] = list(res["criteria"].keys()) == CRITERIA
    res.update(M)
    with open(os.path.join(run, "metrics.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1, ensure_ascii=False)
    print("M8C_METRICS all_success=%s failed=%s" % (res["all_success_criteria"],
                                                    [k for k, v in res["criteria"].items() if not v]))
    return 0 if res["all_success_criteria"] else 1


def main():
    cmd = sys.argv[1]
    if cmd == "mkneg":
        mkneg(*sys.argv[2:5])
    elif cmd == "provenance":
        provenance(*sys.argv[2:6])
    elif cmd == "metrics":
        sys.exit(metrics(*sys.argv[2:7]))
    else:
        print("unknown subcommand"); sys.exit(2)


if __name__ == "__main__":
    main()
