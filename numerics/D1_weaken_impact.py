"""D1_weaken_impact: effect of weakening hypothesis D1 (BMOR Thm 1.1) on n0^{D1}, (G_D1) and C.

Measurement only (user decision 2026-11-27: "tamam, once etkisini olc sonra karar verelim"). No Lean is run.

Variants (critic reviews/20261127-1910-critic.md C2, K4):
  V0  D1 as in Hypotheses.lean (branch "l <= 1.567 => N = 0" kept)  -> regression reference
  V1  branch dropped; for every T >= 5/7: |N - (M_q - chi(-1)/4)| <= E(l)       => N+ = max(0, P_q) everywhere
  V2  V1 and sign-free:                   |N - M_q| <= E(l) + 1/4               => N+ = max(0, P_q) everywhere
      (P_q = M_q + 1/4 + E already uses |Re chi(-1)| <= 1, so the upper majorant of V2 equals that of V1;
       V2 differs only where the LOWER bound is used: Lemma W (W3), lemmaW3_gt_one.)

The existing chain is NOT modified. This script imports
  constants_4d_pre (Nq, sup_box), C_4d (n0_split, sharp, ...), C_lean_sensitivity (build_K, n0_tol), C_4d_A6sharp
  (lemma_U_sharp, C_at, rec)
and swaps only `constants_4d_pre.Nq` (the majorant N^{+,+1}_q used by r^{D1}) per variant at run time.

Usage (project root):
  <data>/venv/Scripts/python.exe -B code/numerics/D1_weaken_impact.py \
      --out results/D1_weaken_impact/<ts> --progress results/_progress/D1_weaken.txt --seed 0
  smoke: add --smoke (P = M = 10^4, tol 1e-3; output not for claims)
Deterministic; the seed is recorded only.
"""
import argparse
import json
import os
import sys
import time
from datetime import datetime
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import C_lean_sensitivity as CL  # noqa: E402  (imports C_4d as C4 and constants_4d_pre as c; adds box counters)
import C_4d_A6sharp as A6  # noqa: E402
from flint import arb, fmpq  # noqa: E402

c, C4 = CL.c, CL.C4
PI, E, ONE, ZERO = c.PI, c.E, c.ONE, c.ZERO
iv2, flu = C4.iv2, C4.flu

C_A = Fr(22, 5)
REF_C_FULL = "2174143521563/500000000000"     # results/4d_C_A6sharp/20261127-153308 result.C_rational_upper
REF_N0D1 = "372453/500000"
REF_N0Z = "3091053/500000"
REF_LEAN = Fr(4353201093663, 10 ** 12)         # results/faz5_const44/20261127-164331 result.C_lean_proved_upper
SEL = (Fr(207, 50), Fr(667, 1250), Fr(3773, 10000), Fr(64670000000000))  # selected point (Version 1.3)
TANGENT_K = Fr(1378497, 200000)                # Cert/BoxN0.lean tangent point (plateau t < 5/7)

PROG = None
T0 = time.time()
STEP = {"done": 0, "total": 1}


def progress(stage, status="calisiyor"):
    if PROG is None:
        return
    now = time.time()
    d, t = STEP["done"], STEP["total"]
    frac = d / t if t else 1.0
    eta = ""
    if 0 < frac < 1:
        eta = datetime.fromtimestamp(T0 + (now - T0) / frac).strftime("%Y-%m-%d %H:%M:%S")
    with open(PROG, "w", encoding="utf-8") as f:
        f.write(f"deney: D1_weaken_impact\nasama: {stage}\nbiten/toplam: {d}/{t} ({100 * frac:.1f}%)\n"
                f"baslangic: {datetime.fromtimestamp(T0).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"son guncelleme: {datetime.fromtimestamp(now).strftime('%Y-%m-%d %H:%M:%S')}\n"
                f"TAHMIN bitis (gozlenen hiza gore, adim sayisindan): {eta}\ndurum: {status}\n")


def A(fr):
    fr = Fr(fr)
    return arb(fmpq(fr.numerator, fr.denominator))


def frs(x):
    return str(c.exact_rat(x))


# ------------------------------------------------------------ majorants per variant
NQ_V0 = c.Nq  # original (D1 verbatim, branch kept)


def _s_of(t):
    lo, hi = t.lower(), t.upper()
    if hi < c.FIVE7:
        return c.FIVE7
    if lo >= c.FIVE7:
        return t
    return c.hull(c.FIVE7, hi)


def _P(qq, s, ell):
    return s / PI * (qq * s / (2 * PI * E)).log() + c.q("0.25") + c.Ecal(ell)


def Nq_V1(qq, t):
    """V1: N+ = max(0, M_q + 1/4 + E(l)) for t >= 5/7, plateau value at 5/7 for t < 5/7; no 1.567 branch."""
    s = _s_of(t)
    ell = (qq * (s + 2) / (2 * PI)).log()
    if not ell.is_finite():
        c.NONFINITE[0] += 1
        return arb.union(ZERO, arb.pos_inf())
    return c.pos(_P(qq, s, ell))


def Nq_V2(qq, t):
    """V2: |N - M_q| <= E + 1/4  =>  N <= M_q + E + 1/4: same formula as V1 (written separately on purpose)."""
    s = _s_of(t)
    ell = (qq * (s + 2) / (2 * PI)).log()
    if not ell.is_finite():
        c.NONFINITE[0] += 1
        return arb.union(ZERO, arb.pos_inf())
    M = s / PI * (qq * s / (2 * PI * E)).log()
    return c.pos(M + c.Ecal(ell) + c.q("0.25"))


def Nq_newregion(qq, t):
    """Only the part that V1/V2 ADD to V0: majorant where l <= 1.567 can hold (boxes straddling 1.567 included)."""
    s = _s_of(t)
    ell = (qq * (s + 2) / (2 * PI)).log()
    if not ell.is_finite():
        c.NONFINITE[0] += 1
        return arb.union(ZERO, arb.pos_inf())
    if ell.lower() > c.C1567:
        return ZERO
    return c.pos(_P(qq, s, ell))


VARIANTS = {"V0": NQ_V0, "V1": Nq_V1, "V2": Nq_V2}


# ------------------------------------------------------------ checks that do not need the box search
def lean_route_checks(n0D1):
    """Cert/BoxN0.lean route of (G_D1) without the hypothesis l > 1.567.
    (a) plateau t < 5/7: tangent bound at k gives P_q(5/7) <= a*y + b (y = log q); need a <= n0 and b <= n0 (y >= 0).
    (b) t >= 5/7: P_q(t) - (t/pi)G <= (0.22737 + 2/4)G + const; need slope <= n0 and const <= 0 (G >= 0).
    (c) the only use of l > 1.567 in those proofs is 1 + l > 0; lower bound of l_q(t) on q >= 3, t >= 5/7."""
    k = A(TANGENT_K)
    c5 = (arb(5) / (14 * PI)).log()
    c19 = (arb(19) / (14 * PI)).log()
    a = 5 / (7 * PI) + c.C22737 + 2 / k
    b = 5 / (7 * PI) * (c5 - 1) + c.q("0.25") - c.q("0.5") + c.C22737 * c19 + 2 * ((1 + c19) / k + k.log() - 1)
    # (b): l <= G - log(2pi); log(1+l) <= (1 + G - log 2pi)/4 + log 4 - 1
    l2p = (2 * PI).log()
    slope_b = c.C22737 + arb(2) / 4
    const_b = c.q("0.25") - c.q("0.5") - c.C22737 * l2p + 2 * ((1 - l2p) / 4 + arb(4).log() - 1)
    ell_min = (arb(3) * (c.FIVE7 + 2) / (2 * PI)).log()
    # value at y = log 3 (the smallest real q allowed) of the true plateau r (V1), for orientation
    return {
        "plateau_slope_a": iv2(a), "plateau_slope_margin_n0_minus_a": iv2(n0D1 - a),
        "plateau_intercept_b": iv2(b), "plateau_intercept_margin_n0_minus_b": iv2(n0D1 - b),
        "plateau_ok_all_y_ge_0": bool((n0D1 - a).lower() >= 0 and (n0D1 - b).lower() >= 0),
        "tge57_slope": iv2(slope_b), "tge57_slope_margin": iv2(n0D1 - slope_b),
        "tge57_const": iv2(const_b), "tge57_ok_all_G_ge_0": bool((n0D1 - slope_b).lower() >= 0 and const_b.upper() <= 0),
        "ell_min_q3_t57": iv2(ell_min), "one_plus_ell_pos": bool((1 + ell_min).lower() > 0),
        "note": "hl : 1567/1000 < ellD1 enters PD1_five_sevenths_le / PD1_ge_le only through hpos : 0 < 1 + l "
                "(statically read from Cert/BoxN0.lean); (a),(b) are linear in y resp. G, so the checks above cover "
                "all q >= 3 regardless of l.",
    }


def w3_checks():
    """Lemma W (W3), lemmaW3_gt_one, large-B branch: count <= dM + E(l1) + E(l2) [+ 1/2 in V2]; proof needs
    E(l1)+E(l2)[+1/2] <= 6X with l_i <= X, l_i >= 0. Lean uses E(l) <= 3l (Ecal_le). For V2 the sharper
    E(l) <= (0.22737+2) l - 1/2 (log(1+l) <= l) gives E1+E2+1/2 <= 4.45474 X - 1/2 <= 6X."""
    l_lo_V1 = (arb(3) * (arb(5) + 2) / (2 * PI)).log()  # T = B - 1 >= 5, q >= 3
    coefE = c.C22737 + 2
    return {
        "V1_bigB_lower_bound_needs_l_gt_1567": False,
        "V1_ell_at_T_eq_B_minus_1_min": iv2(l_lo_V1), "V1_ell_nonneg": bool(l_lo_V1.lower() >= 0),
        "V2_extra_term": "1/2 (parity terms no longer cancel)",
        "V2_E_linear_coef": iv2(coefE), "V2_sum_coef_2E": iv2(2 * coefE),
        "V2_need_2coef_le_6": bool((2 * coefE).upper() <= 6),
        "V2_const_after_plus_half": "-1/2 - 1/2 + 1/2 = -1/2 <= 0",
        "cW_formula_changes": {"V0": False, "V1": False, "V2": False},
        "KD1_changes": {"V0": False, "V1": False, "V2": False},
        "KD1_note": "KD1 = max(0, M_q + 1/4 + E) at T = B0+3 is the D1_upper bound; same formula in V0, V1, V2",
        "cW_enters_C": False,
        "cW_note": "cW is used only in summable_zeroTerm / lemmaHprime (GoodHeights, ExplicitFormulaGRH), "
                   "qualitative; no occurrence in Cert/* (the C formula) - static grep",
    }


# ------------------------------------------------------------ main
def main():
    global PROG, T0
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--progress", default=None)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()
    PROG = args.progress
    T0 = time.time()
    os.makedirs(args.out, exist_ok=True)
    logf = open(os.path.join(args.out, "log.txt"), "a", encoding="utf-8")

    def log(s):
        print(s, flush=True)
        logf.write(s + "\n")
        logf.flush()

    if args.smoke:
        cfg_full = dict(P=10 ** 4, M=10 ** 4, route="lemma", n=1000, tol0=1e-3, tolU=1e-3)
    else:
        cfg_full = dict(P=10 ** 8, M=10 ** 8, route="lemma", n=200000, tol0=1e-6, tolU=1e-12)
    cfg_coarse = dict(P=10 ** 4, M=10 ** 4, route="cheb", n=1000, tolU=1e-3)
    log(f"D1_weaken_impact basladi {datetime.now().isoformat()} prec={c.ctx.prec} args={vars(args)}")
    log(f"full cfg {cfg_full}; coarse cfg {cfg_coarse}")
    STEP["total"] = 2 + 3 * 3 + 2
    M = {"meta": {"experiment": "D1_weaken_impact", "smoke": args.smoke, "prec_bits": c.ctx.prec, "args": vars(args),
                  "cfg_full": cfg_full, "cfg_coarse": cfg_coarse, "selected_point": [str(x) for x in SEL],
                  "n0_params": {"q1": CL.Q1, "t1": CL.T1, "x_star": CL.XS, "t1_zeta": CL.T1Z},
                  "refs": {"C_full_V0": REF_C_FULL, "n0D1": REF_N0D1, "n0z": REF_N0Z, "C_lean": str(REF_LEAN)},
                  "rule": "C <= 22/5 iff arb upper end <= 22/5 and conditions C1-C7 all true; margin = 22/5 - C_upper"},
         "variants": {}}
    mpath = os.path.join(args.out, "metrics.json")

    def dump():
        json.dump(M, open(mpath, "w", encoding="utf-8"), indent=2, ensure_ascii=False)

    progress("build_K full")
    t = time.time()
    Kf, infof = CL.build_K(cfg_full["P"], cfg_full["M"], cfg_full["route"], cfg_full["n"], log)
    log(f"build_K full {time.time() - t:.1f}s")
    STEP["done"] += 1
    progress("build_K coarse")
    Kc, infoc = CL.build_K(cfg_coarse["P"], cfg_coarse["M"], cfg_coarse["route"], cfg_coarse["n"], log)
    STEP["done"] += 1
    M["meta"]["C2m_full"] = infof["C2m_rational"]
    M["meta"]["C2m_coarse"] = infoc["C2m_rational"]

    for vname, nq in VARIANTS.items():
        progress(f"{vname}: n0 (dal-sinir)")
        c.Nq = nq
        CL.N0.clear()
        t = time.time()
        n0r = CL.n0_tol(cfg_full["tol0"], log)
        r = n0r["r"]
        V = {"n0D1_interval": iv2(r["n0D1"]), "n0D1_rational_used": str(r["n0D1_rat"]),
             "n0D1_entries": {k: iv2(v) for k, v in r["D1_entries"].items()}, "n0D1_active_entry": r["D1_active"],
             "n0D1_argmax_logq_t": r["D1_argmax"], "n0D1_box_iter": r["D1_iter"],
             "n0D1_nonfinite_forced_splits": r["D1_nonfinite"],
             "n0z_interval": iv2(r["n0z"]), "n0z_rational_used": str(r["n0z_rat"]),
             "n0_seconds": round(time.time() - t, 1), "n0_boxes": n0r["boxes"]}
        n0 = n0r["n0"]
        # G_D1 margin: n0^{D1} certificate value (Lean) minus sup r^{D1}
        V["G_D1_with_cert_value_372453_500000"] = {
            "holds": bool(r["n0D1"].upper() <= A(Fr(REF_N0D1))),
            "margin_cert_minus_sup_upper": iv2(A(Fr(REF_N0D1)) - r["n0D1"].upper()),
            "margin_cert_minus_sup_interval": iv2(A(Fr(REF_N0D1)) - r["n0D1"])}
        STEP["done"] += 1
        dump()
        progress(f"{vname}: C tam")
        t = time.time()
        evf = A6.C_at(SEL, Kf, n0, cfg_full["tolU"], A6.lemma_U_sharp)
        V["C_full"] = A6.rec(evf, n0r)
        V["C_full"]["seconds"] = round(time.time() - t, 1)
        V["C_full"]["le_22_5"] = bool(evf["C"].upper() <= A(C_A)) and V["C_full"]["all_conditions_ok"]
        V["C_full"]["margin_22_5_minus_C_rational_upper"] = str(C_A - Fr(V["C_full"]["C_rational_upper"]))
        V["C_full"]["margin_decimal"] = float(C_A - Fr(V["C_full"]["C_rational_upper"]))
        log(f"[{vname}] n0D1 {r['n0D1_rat']} in {r['n0D1']} active {r['D1_active']} argmax {r['D1_argmax']}; "
            f"C full {V['C_full']['C_rational_upper']} (cond ok {V['C_full']['all_conditions_ok']})")
        STEP["done"] += 1
        dump()
        progress(f"{vname}: C kaba")
        evc = A6.C_at(SEL, Kc, n0, cfg_coarse["tolU"], A6.lemma_U_sharp)
        V["C_coarse_cheb_P1e4"] = A6.rec(evc, n0r)
        STEP["done"] += 1
        M["variants"][vname] = V
        dump()

    # regression
    V0 = M["variants"]["V0"]
    reg = {"n0D1_matches": V0["n0D1_rational_used"] == REF_N0D1, "n0z_matches": V0["n0z_rational_used"] == REF_N0Z,
           "C_full_matches": V0["C_full"]["C_rational_upper"] == REF_C_FULL}
    reg["all"] = all(reg.values())
    M["regression_V0"] = reg
    log(f"V0 regresyon: {reg}")
    # Lean coarse estimate: Lean value + (coarse C_Vk - coarse C_V0)  (estimate, NOT a Lean result)
    c0 = Fr(V0["C_coarse_cheb_P1e4"]["C_rational_upper"])
    for vname, V in M["variants"].items():
        ck = Fr(V["C_coarse_cheb_P1e4"]["C_rational_upper"])
        same_n0 = V["n0D1_rational_used"] == REF_N0D1 and V["n0z_rational_used"] == REF_N0Z
        est = REF_LEAN + (ck - c0)
        V["lean_coarse_estimate"] = {
            "kind": "identical Lean formula input" if same_n0 else "ESTIMATE (Lean value + coarse delta), not a Lean result",
            "n0_inputs_identical_to_Lean_cert": same_n0,
            "C_lean_estimate": str(est), "C_lean_estimate_decimal": float(est),
            "le_22_5": est <= C_A, "margin_22_5": float(C_A - est)}
    dump()

    # diagnostics: where does the new region (l <= 1.567) reach, under V1 / V2 majorant
    progress("tani: yeni bolge sup")
    lim_q = 2 * PI * c.C1567.exp() / (c.FIVE7 + 2)   # q bound for l <= 1.567 at s = 5/7
    lim_t = 2 * PI * c.C1567.exp() / 3 - 2            # t bound for l <= 1.567 at q = 3
    y1, t1 = arb(12).log(), arb(9)
    D = {"q_max_with_l_le_1567": iv2(lim_q), "t_max_with_l_le_1567_at_q3": iv2(lim_t),
         "box_logq_t": ["log 12", "9"], "box_covers": bool(lim_q.upper() < 12 and lim_t.upper() < 9)}
    c.Nq = Nq_newregion
    c.D1_ONLY = True
    tol = arb(cfg_full["tol0"])
    lo, ub, pt, it = c.sup_box(y1, t1, tol, log)
    c.D1_ONLY = False
    D["sup_rD1_new_region"] = iv2(arb.union(lo, ub))
    D["argmax_logq_t"] = pt
    D["argmax_q"] = None if pt is None else float(c.exact_rat(arb(pt[0]).exp().mid()))
    D["iter"] = it
    D["margin_to_cert_n0D1"] = iv2(A(Fr(REF_N0D1)) - ub)
    # per integer conductor: sup over t of r under V1 (whole t-range in the region)
    c.Nq = Nq_V1
    c.D1_ONLY = True  # D1 part only (zeta part excluded), as in the n0^{D1} box search
    per_q = {}
    for qi in range(3, 12):
        ya = arb(qi).log()

        def f(tt, ya=ya):
            return c.r_box(ya, tt)
        flo, fub = c.sup_1d(f, ZERO, t1, tol)
        # P_q at t = 0 plateau and l at 5/7
        ell57 = (arb(qi) * (c.FIVE7 + 2) / (2 * PI)).log()
        P57 = _P(arb(qi), c.FIVE7, ell57)
        per_q[str(qi)] = {"sup_t_r_V1": iv2(arb.union(flo, fub)), "ell_5_7": iv2(ell57), "P_q_5_7": iv2(P57),
                          "rhs_t0_n0_log_qe": iv2(A(Fr(REF_N0D1)) * (arb(qi) * E).log()),
                          "in_new_region_at_5_7": bool(ell57.upper() <= c.C1567)}
    c.D1_ONLY = False
    D["per_integer_q_V1"] = per_q
    # critic C2 check: q = 11, l = 1.567 (t from l)
    t11 = 2 * PI * c.C1567.exp() / 11 - 2
    s11 = t11 if t11 > c.FIVE7 else c.FIVE7
    P11 = _P(arb(11), s11, (arb(11) * (s11 + 2) / (2 * PI)).log())
    D["critic_q11_l1567"] = {"t": iv2(t11), "s_used": iv2(s11), "P": iv2(P11),
                             "rhs_G_D1": iv2((t11 / PI + A(Fr(REF_N0D1))) * (11 * (t11 + E)).log())}
    M["diagnostics_new_region"] = D
    STEP["done"] += 1
    dump()
    progress("kontroller: Lean yolu ve W3")
    M["lean_GD1_route_without_branch"] = lean_route_checks(A(Fr(REF_N0D1)))
    M["W3"] = w3_checks()
    STEP["done"] += 1
    status = "bitti" if reg["all"] or args.smoke else "basarisiz: V0 regresyonu tutmadi"
    M["meta"]["status"] = status
    M["meta"]["seconds"] = round(time.time() - T0, 1)
    dump()
    progress("bitti", status=status)
    log(f"D1_weaken_impact bitti {datetime.now().isoformat()} ({time.time() - T0:.1f}s); durum: {status}")


if __name__ == "__main__":
    main()
