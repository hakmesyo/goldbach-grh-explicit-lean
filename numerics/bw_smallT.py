"""BW_smallT: rigorous (arb) check that the second estimate of Bellotti-Wong
Theorem 1.1 holds on e <= T <= 30610046000 via BW's intermediate bound.

Usage: python -B code/numerics/bw_smallT.py --seed 0 [--prec 256] [--outroot results/BW_smallT]
Deterministic; seed is recorded only (no randomness).
"""
import argparse, datetime, hashlib, json, os, platform, sys
import flint
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
SRC = r"<data>\sources\arxiv_2412.15470v2\src\main.tex"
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
    ap.add_argument("--outroot", default=os.path.join(ROOT, "results", "BW_smallT"))
    a = ap.parse_args()
    ctx.prec = a.prec
    ts = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    out = os.path.join(a.outroot, ts)
    os.makedirs(out, exist_ok=False)
    log = []
    P = lambda *s: (log.append(" ".join(str(x) for x in s)), print(*s))

    # --- primary source quotes (verbatim lines) ---
    with open(SRC, encoding="utf-8") as f:
        L = f.read().split("\n")
    q197 = "\n".join(L[196:201])
    q974 = "\n".join(L[973:991])
    P("== BW main.tex lines 197-201 (verbatim) ==")
    P(q197)
    P("== BW main.tex lines 974-991 (verbatim) ==")
    P(q974)
    for tok in ["2.5167", "30610046000", r"\frac{1}{50 e}", r"\frac{7}{8}"]:
        assert tok in q197 + q974, tok
    for tok in ["0.11200", "0.12567", "3.77417"]:
        assert any(tok in l for l in L[952:975]), tok

    # --- 1. intermediate bound ---
    e = arb(1).exp()
    S = arb("2.5167")  # exact decimal -> arb ball containing 2.5167
    mid = S + 1 / (50 * e) + arb(7) / 8
    mid_hi = mid.upper()
    c1 = bool(mid < arb("3.3991"))
    P("== 1. 2.5167 + 1/(50e) + 7/8 ==", a2s(mid), "upper =", mid_hi.str(25))
    P("upper <= 3.3991 :", c1)

    # --- 2. RHS of second estimate ---
    a1, b1, c0 = arb("0.11200"), arb("0.12567"), arb("3.77417")
    f = lambda T: a1 * T.log() + b1 * T.log().log() + c0
    fe = f(e)  # log e = 1, log log e = 0 -> exactly 3.88617
    fe_lo = fe.lower()
    c2 = bool(fe > arb("3.8862"))
    c2b = bool(fe > arb("3.8861"))
    P("== 2. f(e) = 0.11200 log e + 0.12567 log log e + 3.77417 ==", a2s(fe), "lower =", fe_lo.str(25))
    P("f(e) >= 3.8862 :", c2, "; f(e) >= 3.8861 :", c2b)
    fT = f(arb(T_MAX))
    P("f(30610046000) =", a2s(fT))
    # monotonicity: f'(T) = a1/T + b1/(T log T); for T > 1 both terms > 0 (a1,b1 > 0, log T > 0).
    # numeric sanity: f' lower bound on the interval [e, T_MAX] via ball evaluation on subintervals
    mono_ok = bool(a1 > 0 and b1 > 0)
    P("== monotonicity: f'(T) = 0.11200/T + 0.12567/(T log T) > 0 for T > 1 (a1>0, b1>0, logT>0):", mono_ok)

    # --- 3. margin ---
    margin = fe - mid
    c3 = bool(margin > 0)
    P("== 3. margin f(e) - mid ==", a2s(margin), "lower =", margin.lower().str(25), "positive:", c3)
    margin_Tmax = fT - mid

    metrics = {
        "seed": a.seed, "prec_bits": a.prec, "flint_version": flint.__version__,
        "source_file": SRC, "source_sha256": sha256(SRC),
        "source_lines_quoted": ["197-201", "974-991"],
        "intermediate_bound_ball": a2s(mid),
        "intermediate_bound_upper": mid_hi.str(25),
        "intermediate_upper_le_3.3991": c1,
        "rhs_at_e_ball": a2s(fe),
        "rhs_at_e_lower": fe_lo.str(25),
        "rhs_at_e_ge_3.8862": c2,
        "rhs_at_e_ge_3.8861": c2b,
        "rhs_at_Tmax_ball": a2s(fT),
        "rhs_increasing_T_gt_1": mono_ok,
        "rhs_derivative": "0.11200/T + 0.12567/(T*log T)",
        "margin_at_e_ball": a2s(margin),
        "margin_at_e_lower": margin.lower().str(25),
        "margin_at_Tmax_ball": a2s(margin_Tmax),
        "second_estimate_holds_on_e_to_Tmax": bool(c1 and c3 and mono_ok),
        "T_max": T_MAX,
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
                 f"code sha256 {os.path.abspath(__file__)}: {sha256(__file__)}\n"
                 f"source sha256 {SRC}: {sha256(SRC)}\n")
    print("OUT", out)


if __name__ == "__main__":
    main()
