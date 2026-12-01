"""paper_numbers: derive the [TODO-NUM] numbers of the paper from existing run records.

No new analysis beyond elementary interval arithmetic on recorded enclosures:
  1. independent recheck (4d_C_recheck) vs main run (4d_C): C upper bounds, relative difference;
  2. non-vacuity ratio C*X0^{1/2}(log X0)^3/(X0/2) for C = 513/100 (and for the 4d_C rational upper bound);
  3. C_lead = F1*F2*(1-eta_*)^{-2}*F3*lambda*a1^2/4 (paper eq. (Clead)) and C - C_lead split into
     N_*-term and rest, from the 4d_C enclosures (interval arithmetic, outward);
  4. method parameters of 4d_C (python-flint version, precision, quadrature T, n, prime cut);
  5. Lean / Lake / Mathlib versions of the clean build (faz5_clean_check/20261127-133540/env.txt).

Usage:
  python -B code/numerics/paper_numbers.py --out results/paper_numbers/<ts> --seed 0
Deterministic; the seed is recorded only.
"""
import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction

import flint
from flint import arb, ctx

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = {
    "main": "results/4d_C/20261126-221304/metrics.json",
    "main_env": "results/4d_C/20261126-221304/env.txt",
    "recheck": "results/4d_C_recheck/20261126-223550/metrics.json",
    "recheck_env": "results/4d_C_recheck/20261126-223550/env.txt",
    "clean_env": "results/faz5_clean_check/20261127-133540/env.txt",
    "clean_metrics": "results/faz5_clean_check/20261127-133540/metrics.json",
    "lc_env": "results/faz5_clean_check_lc/20261127-135137/env.txt",
    "lc_metrics": "results/faz5_clean_check_lc/20261127-135137/metrics.json",
}
PREC = 200


def p(rel):
    return os.path.join(ROOT, rel)


def sha(rel):
    h = hashlib.sha256()
    with open(p(rel), "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def q(s):
    fr = Fraction(s)
    return arb(fr.numerator) / arb(fr.denominator)


def iv(pair):
    """arb enclosing the recorded rational interval [lo, hi]."""
    lo, hi = q(pair[0]), q(pair[1])
    return lo.union(hi)


def out_iv(x, digits=15):
    """outward-rounded decimal interval [lo, hi] as strings, plus arb string."""
    lo = x.lower()
    hi = x.upper()
    s = 10 ** digits
    # outward rounding: floor of (lower*s) minus 1, ceil of (upper*s) plus 1 (safe against arb radius)
    lo_s = (lo * s).floor()
    hi_s = (hi * s).ceil()
    lo_i = int(lo_s.lower().mid().unique_fmpz()) if lo_s.rad() == 0 else int((lo_s.lower()).floor().mid().unique_fmpz()) - 1
    hi_i = int(hi_s.upper().mid().unique_fmpz()) if hi_s.rad() == 0 else int((hi_s.upper()).ceil().mid().unique_fmpz()) + 1
    return {"lower": str(Fraction(lo_i, s)), "upper": str(Fraction(hi_i, s)),
            "lower_dec": _dec(lo_i, digits), "upper_dec": _dec(hi_i, digits), "arb": x.str(20)}


def _dec(i, digits):
    neg = i < 0
    i = abs(i)
    s = str(i).rjust(digits + 1, "0")
    r = s[:-digits] + "." + s[-digits:]
    return ("-" if neg else "") + r


def parse_env_versions(text):
    v = {}
    m = re.search(r"Lean \(version ([0-9.]+), ([^,]+), commit ([0-9a-f]+), (\w+)\)", text)
    if m:
        v["lean_version"], v["lean_target"], v["lean_commit"], v["lean_build"] = m.groups()
    m = re.search(r"Lake version (\S+) \(Lean version ([0-9.]+)\)", text)
    if m:
        v["lake_version"], v["lake_lean_version"] = m.groups()
    m = re.search(r"lean-toolchain: (\S+)", text)
    if m:
        v["lean_toolchain"] = m.group(1)
    m = re.search(r"leanchecker: \S+\s+sha256 ([0-9a-f]{64})", text)
    if m:
        v["leanchecker_sha256"] = m.group(1)
    m = re.search(r"lakefile.toml sha256: ([0-9a-f]{64})", text)
    if m:
        v["lakefile_toml_sha256"] = m.group(1)
    m = re.search(r"lake-manifest.json sha256: ([0-9a-f]{64})", text)
    if m:
        v["lake_manifest_sha256"] = m.group(1)
    man = text.split("--- manifest (name rev)")[1].split("---")[0]
    v["manifest"] = dict(line.split() for line in man.strip().splitlines() if line.strip())
    heads = text.split("--- git HEAD of .lake/packages/*")[1].split("---")[0]
    v["lake_packages_git_head"] = dict(line.split() for line in heads.strip().splitlines() if line.strip())
    v["packages_in_lake_dir_not_in_manifest"] = sorted(
        k for k in v["lake_packages_git_head"] if k not in v["manifest"])
    v["manifest_revs_equal_git_heads"] = all(
        v["lake_packages_git_head"].get(k) == r for k, r in v["manifest"].items())
    srcs = text.split("--- sha256 (all Lean sources of the library)")[1].split("---")[0]
    v["n_lean_sources_hashed"] = len([l for l in srcs.strip().splitlines() if l.strip()])
    v["lean_sources_sha256_of_list"] = hashlib.sha256(srcs.strip().encode()).hexdigest()
    return v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    ctx.prec = PREC
    os.makedirs(p(a.out), exist_ok=True)
    log_lines = []

    def log(s):
        print(s)
        log_lines.append(s)

    M = json.load(open(p(SRC["main"]), encoding="utf-8"))
    R = json.load(open(p(SRC["recheck"]), encoding="utf-8"))
    R_env = open(p(SRC["recheck_env"]), encoding="utf-8").read()
    M_env = open(p(SRC["main_env"]), encoding="utf-8").read()
    out = {"experiment": "paper_numbers", "seed": a.seed, "arb_prec_bits": PREC,
           "inputs": {k: {"path": v, "sha256": sha(v)} for k, v in SRC.items()}}

    # ---------- 1. recheck vs main ----------
    C_main = iv(M["result"]["C_interval"])
    C_main_rat = q(M["result"]["C_rational_upper"])
    C_re = arb(R["metrics"]["C"]["arb"])  # arb string, rigorous enclosure
    C_re_up = R["rigorous_upper_bound_C"]
    diff = C_main - C_re
    rel = diff / C_main
    rel_up = (C_main_rat - arb(repr(C_re_up))) / C_main_rat
    out["1_recheck"] = {
        "C_main_interval": M["result"]["C_interval"],
        "C_main_rational_upper": M["result"]["C_rational_upper"],
        "C_main_upper_decimal": M["result"]["C_upper_decimal"],
        "C_recheck_arb": R["metrics"]["C"]["arb"],
        "C_recheck_rigorous_upper_bound": C_re_up,
        "C_recheck_upper": R["metrics"]["C"]["upper"],
        "C_main_minus_C_recheck": out_iv(diff),
        "relative_difference_(main-recheck)/main": out_iv(rel),
        "relative_difference_of_upper_bounds": out_iv(rel_up),
        "both_le_5.1222": bool(C_main_rat <= q("51222/10000") and arb(repr(C_re_up)) <= q("51222/10000")),
        "recheck_le_main": bool(C_re < C_main),
        "recheck_settings_differ_from_main": {
            "recheck": {k: R["parameters"][k] for k in ("q1", "t1", "x_star", "t1_zeta", "arb_prec_bits", "P", "M_cLambda")},
            "main": {"q1_t1_xstar": M["result"]["selected_parameters"]["q1_t1_xstar"],
                     "t1_zeta": M["result"]["selected_parameters"]["t1_zeta"],
                     "prec_bits": M["meta"]["prec_bits"], "P": M["result"]["selected_parameters"]["P"]},
        },
        "recheck_z0_arb": R["metrics"]["z0"]["arb"], "main_z0_interval": M["constants"]["z0"],
        "recheck_J10_arb": R["metrics"]["J1(0)"]["arb"], "main_J10_interval": M["constants"]["J10"],
        "recheck_env_python_flint": re.search(r"python-flint (\S+)", R_env).group(1),
        "recheck_env_arb_prec": int(re.search(r"arb prec (\d+)", R_env).group(1)),
        "recheck_env_has_code_hash": ("sha256" in R_env),
        "recheck_code_sha256_now": sha("code/numerics/independent/C_recheck.py"),
        "note": "recheck env.txt records no code hash; recheck_code_sha256_now is the file at this run's time, "
                "not proven identical to the 20261126-223550 version",
    }
    log(f"[1] C_main in {C_main.str(15)}  C_recheck {C_re.str(20)}  rel diff {rel.str(6)}")

    # ---------- 2. non-vacuity ratio ----------
    X0 = arb(4) * arb(10) ** 18
    base = X0.sqrt() * X0.log() ** 3 / (X0 / 2)
    r513 = q("513/100") * base
    rmain = C_main_rat * base
    out["2_nonvacuity"] = {
        "X0": "4*10^18",
        "sqrtX0_logX0^3_over_X0/2": out_iv(base, 18),
        "ratio_C_513/100": out_iv(r513, 15),
        "ratio_C_513/100_lt_1": bool(r513 < 1),
        "bound_at_X0_C_513/100": out_iv(q("513/100") * X0.sqrt() * X0.log() ** 3, 3),
        "X0/2": "2000000000000000000",
        "ratio_C_main_rational_upper": out_iv(rmain, 15),
        "check_vs_4d_C_key": M["result"]["nonvacuity_ratio_C_sqrtX0_logX0^3_over_X0/2"],
    }
    log(f"[2] ratio(5.13) = {r513.str(15)}  ratio(C_main) = {rmain.str(15)}")

    # ---------- 3. C_lead ----------
    res = M["result"]
    lam = q(res["selected_parameters"]["lambda"])
    F1, F2, F3 = iv(res["F1"]), iv(res["F2"]), iv(res["F3"])
    eta = iv(res["eta_star"])
    a1 = iv(M["lemma_U"]["a1"])
    pref = F1 * F2 * F3 / (1 - eta) ** 2
    Klead = lam * a1 ** 2 / 4
    Clead = pref * Klead
    Kp = iv(res["K_plus_star"])
    Nterm = iv(res["N_star_term"])
    main_part = pref * Kp
    rest = pref * (Kp - Klead)
    out["3_C_lead"] = {
        "formula": "C_lead = F1*F2*(1-eta_*)^{-2}*F3*lambda*a1^2/4 (paper s3_outline.tex eq:Clead)",
        "inputs": "4d_C enclosures: result.F1, result.F2, result.F3, result.eta_star, lemma_U.a1, "
                  "result.selected_parameters.lambda, result.K_plus_star, result.N_star_term, result.C_interval",
        "prefactor_F1F2F3_over_(1-eta)^2": out_iv(pref, 12),
        "check_prefactor_vs_4d_C_key": res["prefactor_F1F2F3_over_(1-eta)^2"],
        "K_lead_lambda_a1^2/4": out_iv(Klead, 12),
        "check_K_lead_vs_4d_C_key": res["K_leading_a1^2_lam/4"],
        "C_lead": out_iv(Clead, 12),
        "C_minus_C_lead": out_iv(C_main - Clead, 12),
        "split.N_star_term": out_iv(Nterm, 12),
        "split.rest_prefactor_times_(K_plus_star-K_lead)": out_iv(rest, 12),
        "split.sum_minus_(C-C_lead)": out_iv(Nterm + rest - (C_main - Clead), 12),
        "C_over_C_lead": out_iv(C_main / Clead, 12),
        "share_C_lead_in_C": out_iv(Clead / C_main, 12),
        "share_N_star_term_in_C": out_iv(Nterm / C_main, 12),
        "share_rest_in_C": out_iv(rest / C_main, 12),
        "K_plus_star_over_K_lead": out_iv(Kp / Klead, 12),
        "check_K_over_leading_vs_4d_C_key": res["K_over_leading"],
        "recheck_C_lead_from_recheck_metrics": out_iv(
            arb(R["metrics"]["F1"]["arb"]) * arb(R["metrics"]["F2"]["arb"]) * arb(R["metrics"]["F3"]["arb"])
            * arb(R["metrics"]["(1-eta)^-2"]["arb"]) * arb(R["metrics"]["diag_limit_Nstar_to_inf_K=a1^2*lam/4"]["arb"]), 12),
        "note": "diagnostic (full-precision parameters of 4d_C); not a bound used in Theorem A",
    }
    log(f"[3] C_lead in {Clead.str(15)}; C-C_lead in {(C_main - Clead).str(12)}; "
        f"N*-term {Nterm.str(12)}; rest {rest.str(12)}")

    # ---------- 4. method parameters ----------
    out["4_method_params_4d_C"] = {
        "python_flint_version": re.search(r"python-flint (\S+)", M_env).group(1),
        "python_version": re.search(r"python (\S+)", M_env).group(1),
        "arb_precision_bits_env": int(re.search(r"arb precision: (\d+) bits", M_env).group(1)),
        "prec_bits_metrics": M["meta"]["prec_bits"],
        "quad_T": M["meta"]["args"]["quad_T"],
        "quad_n": M["meta"]["args"]["quad_n"],
        "quad_split_point_gamma1m": M["meta"]["args"]["gamma1m"],
        "prime_cut_P": M["meta"]["args"]["prime_cut"],
        "z0_with_quad_n_half": M["4d-6_z0_overcount"]["z0_quad_n_half"],
        "J10_with_quad_n_half": M["4d-6_z0_overcount"]["J10_quad_n_half"],
        "z0_tail_[T,inf)": M["4d-6_z0_overcount"]["tail_z_[T,inf)"],
        "C_4d_py_sha256_recorded": re.search(r"([0-9a-f]{64}) \*code/numerics/C_4d.py", M_env).group(1),
        "C_4d_py_sha256_now": sha("code/numerics/C_4d.py"),
        "cpu": "AMD Ryzen 7 5800H" if "5800H" in M_env else "see env.txt",
    }
    log(f"[4] {out['4_method_params_4d_C']}")

    # ---------- 5. Lean versions ----------
    v = parse_env_versions(open(p(SRC["clean_env"]), encoding="utf-8").read())
    vlc = parse_env_versions(open(p(SRC["lc_env"]), encoding="utf-8").read())
    cm = json.load(open(p(SRC["clean_metrics"]), encoding="utf-8"))
    lm = json.load(open(p(SRC["lc_metrics"]), encoding="utf-8"))
    out["5_lean_versions_clean_build"] = v
    out["5_lean_versions_leanchecker_run_same_as_clean_build"] = {
        k: (vlc.get(k) == v.get(k)) for k in
        ("lean_version", "lean_commit", "lake_version", "manifest", "lake_manifest_sha256",
         "lakefile_toml_sha256", "lean_sources_sha256_of_list", "leanchecker_sha256")}
    # ---------- 6. keys for the paper (copied, not recomputed) ----------
    out["6_clean_build_and_leanchecker_keys"] = {
        "clean_build.exit": cm["build"]["exit"], "clean_build.passed": cm["build"]["passed"],
        "clean_build.seconds_total": cm["build"]["seconds_total"],
        "clean_build.n_modules_built_lines": cm["build"]["n_modules_built_lines"],
        "clean_build.n_error_lines": len(cm["build"]["error_lines"]),
        "clean_build.n_sorry_warning_lines": len(cm["build"]["sorry_warning_lines"]),
        "clean_build.n_print_axioms": cm["print_axioms_from_clean_build"]["n_declarations_printed"],
        "leanchecker.passed": lm["leanchecker"]["passed"],
        "leanchecker.n_modules_checked": lm["leanchecker"]["n_modules_checked"],
        "leanchecker.n_modules_exit0": lm["leanchecker"]["n_modules_exit0"],
        "leanchecker.n_problem_lines": len(lm["leanchecker"]["problem_lines"]),
    }
    log(f"[5] lean {v.get('lean_version')} {v.get('lean_commit')} mathlib {v['manifest'].get('mathlib')}; "
        f"extra pkgs in .lake not in manifest: {v['packages_in_lake_dir_not_in_manifest']}")

    out["env"] = {"python": sys.version, "python_flint": flint.__version__,
                  "code_sha256": {"code/numerics/paper_numbers.py": sha("code/numerics/paper_numbers.py")}}
    with open(p(os.path.join(a.out, "metrics.json")), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    with open(p(os.path.join(a.out, "log.txt")), "w", encoding="utf-8") as f:
        f.write("\n".join(log_lines) + "\n")
    log("wrote " + a.out)


if __name__ == "__main__":
    main()
