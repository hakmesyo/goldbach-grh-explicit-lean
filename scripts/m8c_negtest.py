"""Phase 5 M8c: negative test of the metrics script (code/scripts/m8c_util.py metrics) on SYNTHETIC inputs, run
before the record (<internal> 20261129-2335 K3/T2 hygiene).

Usage: python -B code/scripts/m8c_negtest.py <work_dir (big-file path)> <summary_dir (results/...)>
Builds one synthetic all-pass run (P) and, for each criterion key X of m8c_util.CRITERIA, one synthetic run in
which only the input of X is broken. Pass condition: P gives all criteria true; every broken run gives
criteria[X] = false and all_success_criteria = false. Writes negative_test_summary.json; exit 0 iff all pass.
"""
import copy
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import m8c_util as U  # noqa: E402

PY = sys.executable


def h(s):
    return hashlib.sha256(s.encode()).hexdigest()


def w(p, text):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def base_spec():
    s = {}
    s["prereg_check"] = "ok abc"
    s["olean_start"] = {"n_old_olean": 128, "n_old_olean_equal": 128, "old_olean_all_equal": True}
    s["olean_end"] = {"n_old_olean": 128, "n_old_olean_equal": 128, "old_olean_all_equal": True}
    root_old = "import Goldbach.Basic\n" * 128
    s["m8b_src"] = {"code/lean/Goldbach.lean": h(root_old)}
    for i in range(140):
        s["m8b_src"]["code/lean/Goldbach/F%03d.lean" % i] = h("f%d" % i)
    s["root_head128"] = h(root_old)
    s["src_start"] = dict(s["m8b_src"])
    s["src_start"]["code/lean/Goldbach.lean"] = h(root_old + "import Goldbach.Statement\n")
    s["src_start"]["code/lean/Goldbach/Statement.lean"] = h("new")
    s["src_end"] = dict(s["src_start"])
    s["files"] = {
        "code/lean/Goldbach/Statement.lean": "import Mathlib\n/-- doc mentions sorry -/\ndef Statement.GRH : Prop := True\n",
        "code/lean/Goldbach/StatementBridge.lean": "import Goldbach.Statement\ntheorem x : True := trivial\n",
        "code/lean/Goldbach/BoxSharpParams.lean": "import Goldbach.Cert.BoxLemmaU\ntheorem y : True := trivial\n",
    }
    s["s11"] = ("\\begin{longtable}{ll}\nRow & Lean (\\texttt{GRHHyp}) \\\\ \nRow2 & \\texttt{propKstar\\_analytic\\_holds} \\\\\n"
                "\\midrule\n\\multicolumn{2}{l}{\\emph{Paper only (x)}}\\\\\nThe \\texttt{fooPaperOnly} item & paper only \\\\\n"
                "Forms & script \\\\\n\\bottomrule\n\\end{longtable}\n")
    calls = {}
    for t in ["build_Statement", "build_StatementBridge", "build_BoxSharpParams", "build_root", "elab_Statement",
              "elab_StatementBridge", "elab_BoxSharpParams", "checks", "mkneg", "neg_P", "lc_Statement",
              "lc_StatementBridge", "lc_BoxSharpParams", "rs_root", "toy_build", "toy_lc_Good", "toy_rs_Good",
              "provenance"]:
        calls[t] = [0, 1, 0]
    calls["neg_N1"] = [1, 1, 0]
    calls["neg_N2"] = [1, 1, 0]
    calls["toy_lc_Bad"] = [1, 1, 50]
    calls["toy_rs_Bad"] = [1, 1, 50]
    calls["toy_noskip"] = [1, 1, 0]
    s["calls"] = calls
    ft = ["Goldbach.Final\ttheorem\tGoldbach.Final.final_theoremA",
          "Goldbach.Analytic.Montage\ttheorem\tGoldbach.Analytic.LowOrder.theoremA_used_holds",
          "Goldbach.Analytic.Montage\ttheorem\tGoldbach.Analytic.LowOrder.propKstar_analytic_holds",
          "Goldbach.Elementary.Chebyshev\ttheorem\tGoldbach.Elementary.theoremA_used_of_propKstar",
          "Goldbach.Hypotheses\tdef\tGoldbach.D1_used",
          "Goldbach.Basic\tdef\tGoldbach.GRHHyp"]
    s["ft"] = ft
    s["closure"] = {"statement": (5000, 0, 0), "full": (50000, 0, 0)}
    s["negctrl"] = (5600, 27, 27)
    s["imports"] = "Init,Init,Mathlib"
    s["axioms"] = {n: "[Classical.choice, Quot.sound, propext]" for n in
                   ["StatementBridge.mainTheorem_holds", "StatementBridge.corollary_holds"] + list(U.BS_EXPECTED)}
    s["print_axioms"] = {"StatementBridge.mainTheorem_holds": "propext, Classical.choice, Quot.sound",
                         "StatementBridge.corollary_holds": "propext, Classical.choice, Quot.sound"}
    s["typeconst"] = {"StatementBridge.mainTheorem_holds": "ok=true", "StatementBridge.corollary_holds": "ok=true"}
    s["bs_types"] = dict(U.BS_EXPECTED)
    s["outs"] = {
        "lc_Statement": "replaying Goldbach.Statement\n", "lc_StatementBridge": "replaying Goldbach.StatementBridge\n",
        "lc_BoxSharpParams": "replaying Goldbach.BoxSharpParams\n",
        "rs_root": "replaying Goldbach (x)\nM8B_ROOT parts=1 imports=133 new_constants=0\nM8B_ROOT_OK Goldbach\n",
        "neg_P": "", "neg_N1": "N1.lean:150:2: error: type mismatch\n", "neg_N2": "N2.lean:151:2: error: type mismatch\n",
        "build_root": "Build completed successfully\n",
    }
    s["errs"] = {"toy_lc_Bad": "leanchecker found a problem\n(kernel) declaration type mismatch, 'M8cToy.bad'\n",
                 "toy_rs_Bad": "m8b_root_replay found a problem: (kernel) declaration type mismatch\n"}
    s["mkneg"] = {"P": {"replacements": {}, "bridge_first_line": 140},
                  "N1": {"replacements": {"22 / 5": 2}, "bridge_first_line": 140},
                  "N2": {"replacements": {"4 * 10 ^ 18": 2}, "bridge_first_line": 140}}
    s["prov"] = {"packages": {"mathlib": {"n_olean": 8643, "bytes": 1, "list_sha256": "x"}}, "n_olean_all": 9000,
                 "all_packages_list_sha256": "y", "cache_evidence": {"status": "cache (inferred)"}}
    return s


def materialize(s, d):
    if os.path.exists(d):
        raise SystemExit("work dir exists (use a fresh work dir): " + d)
    run, big, proj = os.path.join(d, "run"), os.path.join(d, "out"), os.path.join(d, "proj")
    os.makedirs(run); os.makedirs(os.path.join(big, "neg"))
    w(os.path.join(run, "prereg_check.txt"), s["prereg_check"] + "\n")
    for lab in ("start", "end"):
        w(os.path.join(run, "olean_compare_%s.json" % lab), json.dumps(s["olean_" + lab]))
    w(os.path.join(run, "build_sha256_start.txt"), "x\n")
    w(os.path.join(d, "m8b_src.txt"), "--- x\n" + "".join("%s *%s\n" % (v, k) for k, v in s["m8b_src"].items()))
    w(os.path.join(run, "sources_sha256_start.txt"), "".join("%s *%s\n" % (v, k) for k, v in s["src_start"].items()))
    w(os.path.join(run, "sources_sha256_end.txt"), "".join("%s *%s\n" % (v, k) for k, v in s["src_end"].items()))
    w(os.path.join(run, "root_head128_sha256.txt"), s["root_head128"] + " *-\n")
    for f, t in s["files"].items():
        w(os.path.join(proj, f), t)
    w(os.path.join(d, "s11.tex"), s["s11"])
    w(os.path.join(run, "calls.txt"), "".join("%s %d %d %d\n" % (k, *v) for k, v in s["calls"].items()))
    ck = ["M8C_STMT_IMPORTS\t" + s["imports"], "M8C_STMT_CONST\tStatement.GRH\tdef"]
    for k, (a, b, c) in s["closure"].items():
        ck.append("M8C_STMT_CLOSURE\t%s\tsize=%d\tgoldbach_names=%d\tgoldbach_modules_other=%d" % (k, a, b, c))
    ck.append("M8C_NEGCTRL_CLOSURE\tGoldbach.Final.final_theoremA\tstatement\tsize=%d\tgoldbach_names=%d\t"
              "goldbach_modules_other=%d" % s["negctrl"])
    for n, t in s["typeconst"].items():
        ck.append("M8C_TYPECONST\t%s\tX\t%s" % (n, t))
    for n, a in s["axioms"].items():
        ck.append("M8C_AXIOMS\t%s\t%s" % (n, a))
    for n, t in s["bs_types"].items():
        ck.append("M8C_BS_TYPE\t%s\t%s" % (n, t))
    ck.append("M8C_FT_SIZE\tGoldbach.Final.final_theoremA\tsize=80000\tgoldbach_module_consts=%d\tmathlib_consts=7"
              % len(s["ft"]))
    ck.extend("M8C_FT_CONST\t" + r for r in s["ft"])
    ck.append("M8C_FC_SIZE\tGoldbach.Final.final_corollaryC\tsize=80001\tgoldbach_module_consts=7\tmathlib_consts=7")
    for n, a in s["print_axioms"].items():
        ck.append("'%s' depends on axioms: [%s]" % (n, a))
    w(os.path.join(big, "checks.out"), "\n".join(ck) + "\n")
    for t in s["calls"]:
        if t == "checks":
            continue
        w(os.path.join(big, t + ".out"), s["outs"].get(t, ""))
        w(os.path.join(big, t + ".err"), s["errs"].get(t, ""))
    w(os.path.join(big, "neg", "mkneg.json"), json.dumps(s["mkneg"]))
    w(os.path.join(run, "provenance_summary.json"), json.dumps(s["prov"]))
    return run, big, proj


def breakers():
    B = {}
    B["a_prereg_sha"] = lambda s: s.__setitem__("prereg_check", "mismatch abc")
    B["b_old_olean_start"] = lambda s: s["olean_start"].update(old_olean_all_equal=False, n_old_olean_equal=127)
    B["c_old_sources_unchanged"] = lambda s: s["src_start"].__setitem__("code/lean/Goldbach/F005.lean", h("changed"))
    B["d_new_sources_forbidden_tokens"] = lambda s: s["files"].__setitem__(
        "code/lean/Goldbach/BoxSharpParams.lean", "theorem y : True := by sorry\n")
    B["e_builds"] = lambda s: s["calls"].__setitem__("build_root", [1, 1, 0])
    B["f_statement_imports"] = lambda s: s["files"].__setitem__(
        "code/lean/Goldbach/Statement.lean", "import Mathlib\nimport Goldbach.Basic\n")
    B["g_statement_closure"] = lambda s: s["closure"].__setitem__("statement", (5000, 1, 0))
    B["h_statement_closure_negctrl"] = lambda s: s.__setitem__("negctrl", (5600, 0, 0))
    B["i_bridge_typeconst_axioms"] = lambda s: s["axioms"].__setitem__(
        "StatementBridge.mainTheorem_holds", "[Classical.choice, Quot.sound, propext, sorryAx]")
    B["j_bridge_negtest"] = lambda s: (s["calls"].__setitem__("neg_N1", [0, 1, 0]), s["outs"].__setitem__("neg_N1", ""))
    B["k_dependency_closure_csv"] = lambda s: s.__setitem__("ft", [r for r in s["ft"] if "final_theoremA" not in r])
    B["l_paper_only_absent"] = lambda s: s["ft"].append("Goldbach.X\ttheorem\tGoldbach.X.fooPaperOnly")
    B["m_proxy_absent"] = lambda s: s["ft"].append("Goldbach.Hypotheses\tdef\tGoldbach.D1_BMOR")
    B["n_closure_negctrl"] = lambda s: s.__setitem__("ft", [r for r in s["ft"] if "theoremA_used_holds" not in r])
    B["o_boxsharp"] = lambda s: s["bs_types"].__setitem__("Goldbach.BoxSharpParams.cbarU_eq_cbar", "1 = 2")
    B["p_leanchecker_new"] = lambda s: s["calls"].__setitem__("lc_Statement", [0, 1, 5])
    B["q_leanchecker_negctrl"] = lambda s: s["calls"].__setitem__("toy_lc_Bad", [0, 1, 50])
    B["r_provenance"] = lambda s: s["calls"].__setitem__("provenance", [1, 1, 0])
    B["s_old_olean_end"] = lambda s: s["olean_end"].update(old_olean_all_equal=False)
    B["t_sources_start_eq_end"] = lambda s: s["src_end"].__setitem__("code/lean/Goldbach/Statement.lean", h("x"))
    return B


def run_metrics(d, s):
    run, big, proj = materialize(s, d)
    p = subprocess.run([PY, "-B", os.path.join(HERE, "m8c_util.py"), "metrics", run, big,
                        os.path.join(d, "m8b_src.txt"), os.path.join(d, "s11.tex"), proj],
                       capture_output=True, text=True)
    m = json.load(open(os.path.join(run, "metrics.json"), encoding="utf-8"))
    return p.returncode, m


def main():
    work, summ_dir = sys.argv[1], sys.argv[2]
    os.makedirs(work, exist_ok=True); os.makedirs(summ_dir, exist_ok=True)
    res = {"cases": {}}
    rc, m = run_metrics(os.path.join(work, "P"), base_spec())
    res["cases"]["P"] = {"exit": rc, "all_success": m["all_success_criteria"],
                         "false": [k for k, v in m["criteria"].items() if not v],
                         "pass": rc == 0 and m["all_success_criteria"] and m["criteria_keys_match_prereg_list"]}
    B = breakers()
    assert list(B) == U.CRITERIA, "breaker list != CRITERIA"
    for k, f in B.items():
        s = copy.deepcopy(base_spec())
        f(s)
        rc, m = run_metrics(os.path.join(work, k), s)
        res["cases"][k] = {"exit": rc, "target_false": not m["criteria"][k], "all_success": m["all_success_criteria"],
                           "false": [x for x, v in m["criteria"].items() if not v],
                           "pass": rc != 0 and not m["criteria"][k] and not m["all_success_criteria"]}
    res["n_cases"] = len(res["cases"])
    res["n_pass"] = sum(1 for v in res["cases"].values() if v["pass"])
    res["all_pass"] = res["n_pass"] == res["n_cases"]
    with open(os.path.join(summ_dir, "negative_test_summary.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1)
    print("M8C_NEGTEST %d/%d pass" % (res["n_pass"], res["n_cases"]))
    for k, v in res["cases"].items():
        print(k, v["pass"], v["false"])
    sys.exit(0 if res["all_pass"] else 1)


if __name__ == "__main__":
    main()
