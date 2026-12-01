"""Phase 5 M8c-mini: negative test of the metrics script (code/scripts/m8c_mini_util.py metrics) on SYNTHETIC
inputs, run before the record.

Usage: python -B code/scripts/m8c_mini_negtest.py <work_dir (big-file path)> <summary_dir (results/...)>
Builds one synthetic all-pass run (P) and, for each criterion key X of m8c_mini_util.CRITERIA, one synthetic run
in which the input of X is broken. Pass condition (per case): P gives all criteria true; every broken run gives
criteria[X] = false and all_success_criteria = false. The summary lists, for every case, ALL criteria that came
out false (a broken input may also falsify a criterion that reads the same file; this is reported, not hidden).
Writes negative_test_summary.json; exit 0 iff all cases pass.
"""
import copy
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import m8c_mini_util as U  # noqa: E402


def h(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def w(p, text):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def fp_out(count_label, names, change=None, pp_change=False):
    lines = ["M8CMINI_FP_COUNT\t%s\t%d" % (count_label, len(names))]
    for n in names:
        tbl = "const Nat [];sort 0;const %s []" % n
        if n in (change or ()):
            tbl += ";nat 21"
        lines.append("M8CMINI_FP\t%s\tdef\t[]\t0\t1\t%s" % (n, tbl))
    v = "Statement.GRH → ... ≤ 22 / 5 * √↑X" if not pp_change else "Statement.GRH → ... ≤ 21 / 5 * √↑X"
    for n in ("Statement.mainTheorem", "Statement.corollary"):
        lines.append("M8CMINI_PP\t%s\ttype\tProp" % n)
        lines.append("M8CMINI_PP\t%s\tvalue\t%s" % (n, v))
    return "\n".join(lines) + "\n"


NAMES = ["Statement.E", "Statement.GRH", "Statement.corollary", "Statement.mainTheorem",
         "Statement.mainTheorem._proof_1"]
EXTRA_TARGET = {"h2_negctrl_scope": "h_fingerprint_negctrl"}


def base_spec():
    s = {}
    s["prereg_check"] = "ok abc"
    s["olean_start"] = {"n_old_olean": 128, "n_old_olean_equal": 128, "old_olean_all_equal": True}
    s["olean_end"] = dict(s["olean_start"])
    s["texts"] = {
        "old_Statement": "import Mathlib\n/-- doc `thm:main` -/\ndef Statement.GRH : Prop := True\n",
        "new_Statement": "import Mathlib\n/-- doc Theorem 1.1; mentions sorry and axiom -/\n-- debug. skipKernelTC\n"
                         "def Statement.GRH : Prop := True\n",
        "old_StatementBridge": "import Goldbach.Statement\n/-! `thm:main` -/\ntheorem x : True := trivial\n",
        "new_StatementBridge": "import Goldbach.Statement\n/-! Theorem 1.1 -/\ntheorem x : True := trivial\n",
    }
    other = {"code/lean/Goldbach/F%03d.lean" % i: h("f%d" % i) for i in range(150)}
    other["code/scripts/m8c_util.py"] = h("u")
    s["other_src"] = other
    s["paper_m8c"] = h("s11 v1")
    s["paper_start"] = h("s11 v2")
    s["paper_end"] = h("s11 v3")
    s["src_start_extra"] = {}
    s["src_end_extra"] = {}
    calls = {t: [0, 1, 0] for t in ["build_Statement", "build_StatementBridge", "build_BoxSharpParams", "build_root",
                                     "elab_Statement", "elab_StatementBridge", "mkfp", "fp_old", "fp_new", "fp_mod",
                                     "fp_neg", "checks", "lc_Statement", "lc_StatementBridge", "rs_root"]}
    s["calls"] = calls
    s["outs"] = {
        "build_Statement": "✔ [1/2] Built Goldbach.Statement (3.0s)\nBuild completed successfully.\n",
        "build_StatementBridge": "✔ [2/3] Built Goldbach.StatementBridge (5.0s)\nBuild completed successfully.\n",
        "build_BoxSharpParams": "Build completed successfully.\n",
        "build_root": "✔ [3/3] Built Goldbach (9.0s)\nBuild completed successfully.\n",
        "elab_Statement": "", "elab_StatementBridge": "",
        "fp_old": fp_out("here", NAMES), "fp_new": fp_out("here", NAMES),
        "fp_mod": fp_out("Goldbach.Statement", NAMES),
        "fp_neg": fp_out("here", NAMES, change=("Statement.mainTheorem", "Statement.mainTheorem._proof_1",
                                                "Statement.corollary"), pp_change=True),
        "checks": ("M8C_STMT_IMPORTS\tInit,Init,Mathlib\n"
                   "M8C_STMT_CLOSURE\tstatement\tsize=5561\tgoldbach_names=0\tgoldbach_modules_other=0\n"
                   "M8C_STMT_CLOSURE\tfull\tsize=53691\tgoldbach_names=0\tgoldbach_modules_other=0\n"
                   "M8C_NEGCTRL_CLOSURE\tGoldbach.Final.final_theoremA\tstatement\tsize=5606\tgoldbach_names=27\t"
                   "goldbach_modules_other=27\n"
                   "M8C_TYPECONST\tStatementBridge.mainTheorem_holds\tStatement.mainTheorem\tok=true\n"
                   "M8C_TYPECONST\tStatementBridge.corollary_holds\tStatement.corollary\tok=true\n"
                   "M8C_AXIOMS\tStatementBridge.mainTheorem_holds\t[Classical.choice, Quot.sound, propext]\n"
                   "M8C_AXIOMS\tStatementBridge.corollary_holds\t[Classical.choice, Quot.sound, propext]\n"
                   "'StatementBridge.mainTheorem_holds' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   "'StatementBridge.corollary_holds' depends on axioms: [propext, Classical.choice, Quot.sound]\n"),
        "lc_Statement": "replaying Goldbach.Statement\n",
        "lc_StatementBridge": "replaying Goldbach.StatementBridge\n",
        "rs_root": "replaying Goldbach (m8b_root_replay)\nM8B_ROOT parts=1 imports=133 new_constants=0\n"
                   "M8B_ROOT_OK Goldbach\n",
    }
    s["mkfp"] = {"neg_replacements_22_5": 2}
    b = {"./lib/lean/Goldbach/F%03d.olean" % i: h("o%d" % i) for i in range(128)}
    for m in ("Statement", "StatementBridge", "BoxSharpParams"):
        b["./lib/lean/Goldbach/%s.olean" % m] = h(m + " m8c")
        b["./ir/Goldbach/%s.c" % m] = h(m + " c m8c")
    b["./lib/lean/Goldbach.olean"] = h("root m8c")
    b["./lib/lean/Mathlib.olean"] = h("mathlib")
    s["build_m8c"] = b
    e = dict(b)
    for m in ("Statement", "StatementBridge"):
        e["./lib/lean/Goldbach/%s.olean" % m] = h(m + " new")
        e["./ir/Goldbach/%s.c" % m] = h(m + " c new")
    e["./lib/lean/Goldbach.olean"] = h("root new")
    s["build_start"] = dict(b)
    s["build_end"] = e
    return s


def materialize(s, d):
    root = os.path.join(d, "root")
    run = os.path.join(d, "run")
    big = os.path.join(d, "big")
    out = os.path.join(big, "out")
    t = s["texts"]
    w(os.path.join(root, "code/lean/Goldbach/Statement.lean"), t["new_Statement"])
    w(os.path.join(root, "code/lean/Goldbach/StatementBridge.lean"), t["new_StatementBridge"])
    w(os.path.join(big, "old_Statement.lean"), t["old_Statement"])
    w(os.path.join(big, "old_StatementBridge.lean"), t["old_StatementBridge"])
    m8c_src = dict(s["other_src"])
    m8c_src["code/lean/Goldbach/Statement.lean"] = h(t["old_Statement"])
    m8c_src["code/lean/Goldbach/StatementBridge.lean"] = h(t["old_StatementBridge"])
    m8c_src["paper/sections/s11_lean.tex"] = s["paper_m8c"]
    start = dict(s["other_src"])
    start["code/lean/Goldbach/Statement.lean"] = h(t["new_Statement"])
    start["code/lean/Goldbach/StatementBridge.lean"] = h(t["new_StatementBridge"])
    start["code/scripts/m8c_mini_util.py"] = h("mini")
    end = dict(start)
    start.update(s["src_start_extra"])
    end.update(s["src_end_extra"])
    start["paper/sections/s11_lean.tex"] = s["paper_start"]
    end["paper/sections/s11_lean.tex"] = s["paper_end"]

    def lst(dct, head):
        return head + "\n" + "".join("%s *%s\n" % (v, k) for k, v in sorted(dct.items()))
    w(os.path.join(root, U.M8C_RUN, "sources_sha256_end.txt"), lst(m8c_src, "--- record end"))
    w(os.path.join(root, U.M8C_RUN, "build_sha256_end.txt"), lst(s["build_m8c"], "")[1:])
    w(os.path.join(run, "sources_sha256_start.txt"), lst(start, "--- record start"))
    w(os.path.join(run, "sources_sha256_end.txt"), lst(end, "--- record end"))
    w(os.path.join(run, "build_sha256_start.txt"), lst(s["build_start"], "")[1:])
    w(os.path.join(run, "build_sha256_end.txt"), lst(s["build_end"], "")[1:])
    w(os.path.join(run, "prereg_check.txt"), s["prereg_check"] + "\n")
    w(os.path.join(run, "olean_compare_start.json"), json.dumps(s["olean_start"]))
    w(os.path.join(run, "olean_compare_end.json"), json.dumps(s["olean_end"]))
    w(os.path.join(run, "calls.txt"), "".join("%s %d %d %d\n" % (k, *v) for k, v in s["calls"].items()))
    for k, v in s["outs"].items():
        w(os.path.join(out, k + ".out"), v)
        w(os.path.join(out, k + ".err"), "")
    w(os.path.join(out, "fp", "mkfp.json"), json.dumps(s["mkfp"]))
    return run, out, root


def run_case(s, d):
    run, out, root = materialize(s, d)
    rc = U.metrics(run, out, root)
    m = U.readj(os.path.join(run, "metrics.json"))
    return rc, m


def breakers():
    B = {}
    B["a_prereg_sha"] = lambda s: s.__setitem__("prereg_check", "mismatch abc")
    B["b_old_olean_start"] = lambda s: s.__setitem__(
        "olean_start", {"n_old_olean": 128, "n_old_olean_equal": 127, "old_olean_all_equal": False})

    def c(s):
        s["src_start_extra"] = {"code/lean/Goldbach/F007.lean": h("changed")}
        s["src_end_extra"] = {"code/lean/Goldbach/F007.lean": h("changed")}
    B["c_sources_vs_m8c"] = c

    def d(s):
        for k in ("old_Statement", "new_Statement"):
            s["texts"][k] += "theorem z : True := sorry\n"
    B["d_forbidden_tokens"] = d
    B["e_builds"] = lambda s: s["calls"].__setitem__("build_root", [1, 1, 0])

    def f(s):
        s["texts"]["new_Statement"] = s["texts"]["new_Statement"].replace(":= True", ":= False")
    B["f_comment_only_source_diff"] = f
    B["g_fingerprint_equal"] = lambda s: s["outs"].__setitem__("fp_new", fp_out("here", NAMES, change=("Statement.E",)))
    B["h_fingerprint_negctrl"] = lambda s: s["outs"].__setitem__("fp_neg", fp_out("here", NAMES))
    B["h2_negctrl_scope"] = lambda s: s["outs"].__setitem__("fp_neg", fp_out(
        "here", NAMES, change=("Statement.mainTheorem", "Statement.E"), pp_change=True))
    B["i_bridge_typeconst_axioms"] = lambda s: s["outs"].__setitem__("checks", s["outs"]["checks"].replace(
        "Statement.corollary\tok=true", "Statement.corollary\tok=false"))
    B["j_statement_closure"] = lambda s: s["outs"].__setitem__("checks", s["outs"]["checks"].replace(
        "size=5561\tgoldbach_names=0", "size=5561\tgoldbach_names=1"))
    B["k_leanchecker"] = lambda s: s["outs"].__setitem__("lc_Statement", "replaying Goldbach.Statement\nextra\n")
    B["l_boxsharp_unchanged"] = lambda s: s["build_end"].__setitem__("./lib/lean/Goldbach/BoxSharpParams.olean",
                                                                     h("bs changed"))
    B["m_new_oleans_rebuilt"] = lambda s: s["outs"].__setitem__("build_Statement", "Build completed successfully.\n")
    B["n_old_olean_end"] = lambda s: s.__setitem__(
        "olean_end", {"n_old_olean": 128, "n_old_olean_equal": 127, "old_olean_all_equal": False})
    B["o_build_diff_scope"] = lambda s: s["build_end"].__setitem__("./lib/lean/Mathlib.olean", h("mathlib changed"))
    B["p_sources_start_eq_end"] = lambda s: s.__setitem__("src_end_extra",
                                                          {"code/lean/Goldbach/F009.lean": h("changed")})
    return B


def main():
    work, summ_dir = sys.argv[1], sys.argv[2]
    os.makedirs(work, exist_ok=True)
    os.makedirs(summ_dir, exist_ok=True)
    res = {}
    rc, m = run_case(base_spec(), os.path.join(work, "P"))
    falses = [k for k in U.CRITERIA if not m["criteria"][k]]
    res["P"] = {"pass": rc == 0 and m["all_success_criteria"] and not falses, "false_criteria": falses}
    B = breakers()
    targets = {k: k for k in U.CRITERIA}
    targets.update(EXTRA_TARGET)
    assert [k for k in B if k not in EXTRA_TARGET] == U.CRITERIA, "breaker keys must equal CRITERIA"
    for case in B:
        k = targets[case]
        s = copy.deepcopy(base_spec())
        B[case](s)
        rc, m = run_case(s, os.path.join(work, case))
        falses = [x for x in U.CRITERIA if not m["criteria"][x]]
        res[case] = {"target": k, "pass": (not m["criteria"][k]) and (not m["all_success_criteria"]) and rc != 0,
                     "false_criteria": falses, "only_target_false": falses == [k]}
    n_pass = sum(1 for v in res.values() if v["pass"])
    summary = {"n_cases": len(res), "n_pass": n_pass, "all_pass": n_pass == len(res),
               "cases_with_other_false_criteria": {k: v["false_criteria"] for k, v in res.items()
                                                   if k != "P" and not v["only_target_false"]},
               "cases": res}
    with open(os.path.join(summ_dir, "negative_test_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=1)
    print("M8CMINI_NEGTEST %d/%d pass; other-false: %s" % (n_pass, len(res),
                                                           summary["cases_with_other_false_criteria"]))
    sys.exit(0 if summary["all_pass"] else 1)


if __name__ == "__main__":
    main()
