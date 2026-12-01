"""Phase 5 "M2½" (constant renewal C = 22/5, Sürüm 1.3): summarise a run into metrics.json.

Usage: python -B code/scripts/faz5_const44_metrics.py <run_dir> <build_exit> <build_seconds> <seed> <total_seconds>
Every value is parsed from files of the run dir (build_log.txt, print_axioms.txt, cert_box/cert_python.json,
gen_all/bounds.json, gen_all/check.json, gen_estar/gen_estar_report.json, regress_v11/regression.json) or from
the Lean sources; nothing is estimated. Exit code 1 if a success criterion of prereg.md fails.
"""
import json
import os
import re
import sys
from fractions import Fraction as Fr

run, rc, bsecs, seed, tsecs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN = os.path.join(ROOT, "code", "lean")
G = os.path.join(LEAN, "Goldbach")
STD = {"propext", "Classical.choice", "Quot.sound"}
CA = Fr(22, 5)
COARSE = Fr(870261034683, 200000000000)
FULL = Fr(2174143521563, 500000000000)

# ---------------------------------------------------------------- #print axioms
ax = {}
lines = open(os.path.join(run, "print_axioms.txt"), encoding="utf-8").read().splitlines()
for l in lines:
    m = re.search(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", l)
    if m:
        ax[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        continue
    m = re.search(r"'(\S+?)' does not depend on any axioms", l)
    if m:
        ax[m.group(1)] = []
src_ax = open(os.path.join(G, "Cert", "Const44Axioms.lean"), encoding="utf-8").read()
print_cmds = re.findall(r"^#print axioms (\S+)", src_ax, re.M)


def thms(path, ns):
    src = open(path, encoding="utf-8").read()
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return [ns + n for n in re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M)]


ek = thms(os.path.join(G, "Analytic", "LemmaEK.lean"), "Goldbach.Analytic.LemmaEK.")
bu = thms(os.path.join(G, "Cert", "BoxLemmaU.lean"), "Goldbach.Cert.Box.")


def stmt(path, name):
    src = open(path, encoding="utf-8").read()
    m = re.search(r"^(?:theorem|lemma) " + re.escape(name) + r"\b(.*?):= by", src, re.M | re.S)
    if not m:
        m = re.search(r"^(?:theorem|lemma) " + re.escape(name) + r"\b(.*?):=", src, re.M | re.S)
    return " ".join(("theorem " + name + m.group(1)).split()) if m else ""


# ---------------------------------------------------------------- build log
log = open(os.path.join(run, "build_log.txt"), encoding="utf-8", errors="replace").read()
wall = {m: int(t) for m, t in re.findall(r"== lake build (\S+(?: \(root target Goldbach\))?) done seconds=(\d+)", log)}
errors = [l for l in log.splitlines() if re.match(r"^(✖|error)", l.strip())]
sorry_warn = [l for l in log.splitlines() if "declaration uses" in l and "sorry" in l]
root_sec = log.split("== lake build (root target Goldbach) start")[-1] if "== lake build (root target Goldbach) start" in log else ""
root_ok = "Build completed successfully" in root_sec
jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", root_sec)
built = re.findall(r"Built (Goldbach\S*) \((\S+)\)", log)

# ---------------------------------------------------------------- forbidden tokens (comments stripped)
PAT = re.compile(r"\bsorry\b|\badmit\b|native_decide|^\s*axiom\b")
hits = []
files = ["Goldbach.lean"] + sorted(os.path.relpath(os.path.join(dp, f), LEAN).replace(os.sep, "/")
                                  for dp, _, fs in os.walk(G) for f in fs if f.endswith(".lean"))
for f in files:
    src = open(os.path.join(LEAN, f), encoding="utf-8").read()
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    for i, line in enumerate(src.splitlines(), 1):
        if PAT.search(line.split("--")[0]):
            hits.append(f"{f}:{i}: {line.strip()}")
root_src = open(os.path.join(LEAN, "Goldbach.lean"), encoding="utf-8").read()
root_imports = {m: (f"import {m}\n" in root_src) for m in ("Goldbach.Analytic.LemmaEK", "Goldbach.Cert.Const44Axioms")}

# ---------------------------------------------------------------- numbers
cp = json.load(open(os.path.join(run, "cert_box", "cert_python.json"), encoding="utf-8"))
bj = json.load(open(os.path.join(run, "gen_all", "bounds.json"), encoding="utf-8"))
ck = json.load(open(os.path.join(run, "gen_all", "check.json"), encoding="utf-8"))
ge = json.load(open(os.path.join(run, "gen_estar", "gen_estar_report.json"), encoding="utf-8"))
rg = json.load(open(os.path.join(run, "regress_v11", "regression.json"), encoding="utf-8"))
compose = open(os.path.join(G, "Cert", "Compose.lean"), encoding="utf-8").read()
m = re.search(r"theorem C_formula_bounds_le :.*?≤ \((\d+) / (\d+) : ℝ\) := by", compose, re.S)
C_lean = Fr(int(m.group(1)), int(m.group(2))) if m else None
assert C_lean is not None and C_lean == Fr(bj["C_composed_upper"])
cA_def = re.search(r"noncomputable def C_A : ℝ := (\S+) / (\S+)", open(os.path.join(G, "TheoremA.lean"), encoding="utf-8").read())
C_A_lean = Fr(int(cA_def.group(1)), int(cA_def.group(2)))


def ok(*names):
    return all(n in ax and set(ax[n]) <= STD for n in names)


EKp = os.path.join(G, "Analytic", "LemmaEK.lean")
items = {
    "LemmaE": {"done": ok("Goldbach.Analytic.LemmaEK.lemmaE", "Goldbach.Analytic.LemmaEK.triangle_swap",
                          "Goldbach.Analytic.LemmaEK.inv_eq_lintegral", "Goldbach.Analytic.LemmaEK.exp_part_le"),
               "statement": stmt(EKp, "lemmaE"), "statement_tonelli_step": stmt(EKp, "triangle_swap")},
    "LemmaK": {"done": ok("Goldbach.Analytic.LemmaEK.lemmaK", "Goldbach.Analytic.LemmaEK.lemmaK_curve",
                          "Goldbach.Analytic.LemmaEK.H_nonneg", "Goldbach.Analytic.LemmaEK.e_lt_one_add_sqrt_three",
                          "Goldbach.Analytic.LemmaEK.two_add_two_div_e_sub_e_pos_iff"),
               "statement": stmt(EKp, "lemmaK"), "statement_curve": stmt(EKp, "lemmaK_curve"),
               "statement_H": stmt(EKp, "H_nonneg"), "statement_e": stmt(EKp, "e_lt_one_add_sqrt_three")},
    "a0_natural_box_certificate": {"done": ok("Goldbach.Cert.Box.a0_segment_le", "Goldbach.Cert.Box.a0_curve_le",
                                              "Goldbach.Cert.Sharp.enc_a0Val", "Goldbach.Cert.Sharp.a0_le"),
                                   "A0": cp["N26"]["A0"], "A0_decimal": cp["N26"]["A0_decimal"],
                                   "n_boxes": cp["N26"]["n_boxes"], "n_anchors": cp["N26"]["n_anchors"],
                                   "cbar_upper": cp["N26"]["cbar_upper"],
                                   "diag_max_sqrt_kl_phi0_natural_mpmath": cp["N26"].get("diag_sqrt_kl_phi0_natural_max_mpmath"),
                                   "diag_argmax_u": cp["N26"].get("diag_argmax_u_mpmath"),
                                   "diag_A0_minus_max": cp["N26"].get("diag_A0_minus_max")},
    "a1": {"done": ok("Goldbach.Cert.Sharp.enc_a1Val", "Goldbach.Cert.Sharp.phi1_le"), **{k: bj["a1"][k] for k in
           ("upper", "upper_float", "n_pieces", "cbar_upper")}},
    "Estar_46_monomials": {"done": ok("Goldbach.Cert.Box.estar_all", "Goldbach.Cert.Estar.anti_sN",
                                      "Goldbach.Cert.Estar.anti_iN", "Goldbach.Cert.Estar.anti_QJZ",
                                      "Goldbach.Cert.Estar.anti_QJH", "Goldbach.Cert.Estar.anti_QB1",
                                      "Goldbach.Cert.Estar.anti_QB2", "Goldbach.Cert.Estar.KN_le"),
                           "n_monomials_2b": cp["N10"]["n_monomials"], "n_fail_2b": cp["N10"]["n_fail"],
                           "n_monomials_2c": ge["n_monomials"], "per_Q": ge["per_Q"],
                           "min_A7_margin_2c": ge["min_A7_margin"], "M10_c_lo": ge["forms"]["M10"]["c_lo"]},
    "C_le_C_A": {"done": ok("Goldbach.Cert.Sharp.C_le_C_A", "Goldbach.Cert.Sharp.C_formula_bounds_le"),
                 "statement": stmt(os.path.join(G, "Cert", "Compose.lean"), "C_le_C_A"),
                 "C_A_in_Lean": str(C_A_lean)},
    "propKstar_numeric_full": {"done": ok("Goldbach.Cert.Estar.propKstar_numeric_full",
                                          "Goldbach.Cert.Estar.propKstar_numeric")},
    "theoremA_of_propKstar": {"done": ok("Goldbach.Elementary.theoremA_of_propKstar",
                                         "Goldbach.Elementary.corollaryC_of_propKstar"),
                              "statement_TheoremA_final_has_22_5": "(E X : ℝ) ≤ 22 / 5 * Real.sqrt X" in
                              open(os.path.join(G, "TheoremA.lean"), encoding="utf-8").read()},
    "TheoremA_v11_lemmas_kept": {"done": ok("Goldbach.C_4d_le_C_A", "Goldbach.C_v10_le_C_A", "Goldbach.C_coarse_le_C_A",
                                            "Goldbach.C_A_sub_coarse", "Goldbach.C_formula_reported_le_C_A",
                                            "Goldbach.C_le_C_A_of_factor_bounds")},
}
budget = {
    "reference_coarse_C_upper": str(COARSE), "reference_coarse_C_upper_decimal": float(COARSE),
    "reference_full_C_upper": str(FULL), "reference_full_C_upper_decimal": float(FULL),
    "lean_budget_total": float(CA - COARSE),
    "lean_proved_C_upper": str(C_lean), "lean_proved_C_upper_decimal": float(C_lean),
    "margin_C_A_minus_lean": float(CA - C_lean),
    "lean_minus_coarse": float(C_lean - COARSE), "lean_minus_full": float(C_lean - FULL),
    "budget_used_fraction": float((C_lean - COARSE) / (CA - COARSE)),
    "dC_one_group_at_a_time_from_coarse (check_sharp; not additive)": ck["dC_one_group_at_a_time_from_coarse"],
    "dC_total_arb_coarse_to_lean_inputs": ck["dC_total_arb_coarse_to_lean_inputs"],
    "lean_rounding_loss": ck["lean_rounding_loss"],
    "transcription_ok": ck["transcription_ok"],
    "cert_box_C_budget": cp["C_budget"],
}
res = {
    "experiment": "faz5_const44",
    "seed": seed,
    "params": {"version": "1.3", "C_A": "22/5", "b": "207/50", "lambda": "667/1250", "kappa": cp["kappa"],
               "N_star": "64670000000000", "X0": "4000000000000000000", "a0_formula": cp["a0_formula"]},
    "result": {"C_lean_proved_upper": str(C_lean), "C_lean_proved_upper_decimal": float(C_lean),
               "C_lean_le_C_A": C_lean <= CA, "C_A": "22/5"},
    "budget": budget,
    "regression_v11": {"all_byte_identical": rg["all_byte_identical"],
                       "cert_python_equal": rg["cert_python_v11_equal_to_step2b_except_new_keys"],
                       "files": {k: v["byte_identical"] for k, v in rg["files"].items()}},
    "build": {"exit": rc, "seconds_total_build": bsecs, "per_module_seconds": wall, "root_target_ok": root_ok,
              "root_jobs": jobs[-1] if jobs else None, "built_lines": len(built),
              "error_lines": len(errors), "sorry_warning_lines": len(sorry_warn)},
    "total_seconds_record_run": tsecs,
    "n_print_axioms_commands": len(print_cmds),
    "n_print_axioms_lines": len(ax),
    "n_print_axioms_file_lines": len(lines),
    "print_axioms_each_once": sorted(print_cmds) == sorted(ax.keys()) and len(lines) == len(ax),
    "all_LemmaEK_BoxLemmaU_theorems_printed": set(ek + bu) <= set(print_cmds),
    "n_theorems_LemmaEK": len(ek), "n_theorems_BoxLemmaU": len(bu),
    "all_standard_only": all(set(v) <= STD for v in ax.values()) and len(ax) > 0,
    "nonstandard": {k: v for k, v in ax.items() if not set(v) <= STD},
    "forbidden_token_lines_in_code_all_sources": hits,
    "root_imports": root_imports,
    "items": items,
}
crit = (rc == 0 and root_ok and not errors and not sorry_warn and res["all_standard_only"]
        and res["print_axioms_each_once"] and res["all_LemmaEK_BoxLemmaU_theorems_printed"] and not hits
        and all(root_imports.values()) and all(v["done"] for v in items.values())
        and items["theoremA_of_propKstar"]["statement_TheoremA_final_has_22_5"]
        and res["result"]["C_lean_le_C_A"] and C_A_lean == CA and ck["transcription_ok"]
        and rg["all_byte_identical"] and rg["cert_python_v11_equal_to_step2b_except_new_keys"])
res["all_success_criteria"] = crit
json.dump(res, open(os.path.join(run, "metrics.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps({k: res[k] for k in ("result", "build", "all_standard_only", "all_success_criteria",
                                      "n_print_axioms_lines")}, ensure_ascii=False))
sys.exit(0 if crit else 1)
