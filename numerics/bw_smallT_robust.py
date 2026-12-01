"""BW_smallT_robust: rigorous (arb) robustness of the BW small-T step.

On e <= T <= 30610046000, BW's second estimate follows from the intermediate bound
|S(T)| + 1/(50e) + 7/8 <= f(T), f(T) = 0.11200 log T + 0.12567 log log T + 3.77417,
whenever S* + 1/(50e) + 7/8 <= f(e) = 3.88617 (f increasing for T > 1).
Computes S*_max = f(e) - 1/(50e) - 7/8, the margin for S* = 3, and 2.5167 / S*_max.

Usage: python -B code/numerics/bw_smallT_robust.py --seed 0 [--prec 256]
Deterministic; seed is recorded only (no randomness).
"""
import argparse, datetime, hashlib, json, os, platform, sys
import flint
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
T_MAX = 30610046000


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def a2s(x):
    return x.str(30, radius=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--prec", type=int, default=256)
    ap.add_argument("--outroot", default=os.path.join(ROOT, "results", "BW_smallT_robust"))
    a = ap.parse_args()
    ctx.prec = a.prec
    ts = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    out = os.path.join(a.outroot, ts)
    os.makedirs(out, exist_ok=False)
    log = []
    P = lambda *s: (log.append(" ".join(str(x) for x in s)), print(*s))

    e = arb(1).exp()
    a1, b1, c0 = arb("0.11200"), arb("0.12567"), arb("3.77417")
    f = lambda T: a1 * T.log() + b1 * T.log().log() + c0
    fe = f(e)
    P("f(e) =", a2s(fe))
    corr = 1 / (50 * e) + arb(7) / 8
    P("1/(50e) + 7/8 =", a2s(corr))

    # 1. S*_max
    smax = fe - corr
    P("== 1. S*_max = f(e) - 1/(50e) - 7/8 ==", a2s(smax),
      "lower =", smax.lower().str(25), "upper =", smax.upper().str(25))
    smax_gt_3 = bool(smax > 3)
    smax_lt_3_004 = bool(smax < arb("3.004"))
    P("S*_max > 3 :", smax_gt_3, "; S*_max < 3.004 :", smax_lt_3_004)

    # 2. S* = 3
    lhs3 = arb(3) + corr
    m3 = fe - lhs3
    c3 = bool(m3 > 0)
    P("== 2. S*=3: 3 + 1/(50e) + 7/8 =", a2s(lhs3), "; margin f(e) - lhs =", a2s(m3),
      "lower =", m3.lower().str(25), "positive:", c3)
    m3_Tmax = f(arb(T_MAX)) - lhs3
    P("margin at T = 30610046000 for S*=3:", a2s(m3_Tmax))
    mono_ok = bool(a1 > 0 and b1 > 0)
    P("f'(T) = 0.11200/T + 0.12567/(T log T) > 0 for T > 1:", mono_ok)

    # 3. ratio
    ratio = arb("2.5167") / smax
    slack = smax - arb("2.5167")
    P("== 3. 2.5167 / S*_max =", a2s(ratio), "; S*_max - 2.5167 =", a2s(slack))

    metrics = {
        "seed": a.seed, "prec_bits": a.prec, "flint_version": flint.__version__,
        "T_range": [ "e", T_MAX ],
        "rhs_at_e_ball": a2s(fe),
        "correction_1_over_50e_plus_7_8_ball": a2s(corr),
        "S_star_max_ball": a2s(smax),
        "S_star_max_lower": smax.lower().str(25),
        "S_star_max_upper": smax.upper().str(25),
        "S_star_max_gt_3": smax_gt_3,
        "S_star_max_lt_3.004": smax_lt_3_004,
        "S3_lhs_ball": a2s(lhs3),
        "S3_margin_at_e_ball": a2s(m3),
        "S3_margin_at_e_lower": m3.lower().str(25),
        "S3_margin_positive": c3,
        "S3_margin_at_Tmax_ball": a2s(m3_Tmax),
        "rhs_increasing_T_gt_1": mono_ok,
        "S3_second_estimate_holds_on_e_to_Tmax": bool(c3 and mono_ok),
        "ratio_2.5167_over_S_star_max_ball": a2s(ratio),
        "slack_S_star_max_minus_2.5167_ball": a2s(slack),
    }
    with open(os.path.join(out, "metrics.json"), "w", encoding="utf-8") as fo:
        json.dump(metrics, fo, indent=2, ensure_ascii=False)
    with open(os.path.join(out, "log.txt"), "w", encoding="utf-8") as fo:
        fo.write("\n".join(log) + "\n")
    with open(os.path.join(out, "seeds.txt"), "w") as fo:
        fo.write(f"seed={a.seed} (deterministic computation; no randomness used)\n")
    with open(os.path.join(out, "command.txt"), "w") as fo:
        fo.write("cwd: " + os.getcwd() + "\n" + "command: " + sys.executable + " -B " + " ".join(sys.argv) + "\n")
    with open(os.path.join(out, "env.txt"), "w") as fo:
        fo.write(f"python: {sys.version}\nplatform: {platform.platform()}\nprocessor: {platform.processor()}\n"
                 f"python-flint: {flint.__version__}\narb prec bits: {a.prec}\n"
                 f"code sha256 {os.path.abspath(__file__)}: {sha256(__file__)}\n")
    print("OUT", out)


if __name__ == "__main__":
    main()
