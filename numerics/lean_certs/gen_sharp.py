"""Faz 5 adim 2a: K^+_*, eta_*, F2, N-terimi, (C1)-(C4),(C7), (E*)(i) ve a_1 (Lemma U) icin Lean sertifika ureteci.

Formul: code/numerics/C_4d.py sharp(), eta_star(), X0_term(), lemma_U() (a_1 kismi) ile BIREBIR ayni sira
(lemmas_4c_part3.md §9.1, §9.2, §5R). Dis girdiler (2b <internal> kutu/kareleme sertifikalari):
n0^{D1}, n0^zeta, a_0, z_0, J_1(0) -> Lean'de `Inputs` yapisi + `Inputs.Bounds` hipotezleri.
a_1, n0^{D1}'e bagli olarak burada sertifikalanir (LemmaUa1.lean: parcali tegetle polinom esitsizligi).

Uretilen dosyalar: SharpDefs.lean, SharpBounds.lean, LemmaUa1.lean, Compose.lean.
"""
import os
import sys
from fractions import Fraction as Fr

from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..")))
import dsl  # noqa: E402
from dsl import (A, Atom, Def, Fn, Prover, R, Rat, Var, cbrt, log, mx, pos, rnd_dn, rnd_up,  # noqa: E402
                 sqrt, sqrt_up)
import params  # noqa: E402

ctx.prec = 200

# ------------------------------------------------------------------ 2b girdileri (adim 2b'nin Lean'de kanitli sinirlari)
# results/faz5_step2b/20261127-001110; Goldbach.Cert.Box: n0D1 = 372453/500000, n0Zeta = 3091053/500000,
# a0 <= A0 = 102757/10000 (a0_segment_le, a0_curve_le), z0 <= 77/4 (z0_le),
# J10(c) <= 1029/1000 + 1017/1000 c (J10_le; c = c_L11, ust ucu enc_cL11'den; generate() icinde doldurulur)
# a0 ve parametreler surume baglidir (params.py; --params): HYP["a0"] = params.P()["A0"] (generate() icinde).
HYP = {
    "n0D1": Fr(372453, 500000),
    "n0z": Fr(3091053, 500000),
    "a0": None,
    "z0": Fr(77, 4),
    "J10": None,
}
J10_A, J10_B = Fr(1029, 1000), Fr(1017, 1000)


def CA_TARGET():
    return params.P()["CA"]


def CA_TXT():
    return params.lean_q(params.P()["CA"])


def atoms(eres):
    PI = Atom("Real.pi", "enc_pi", Fr(314159265358979323846, 10 ** 20), Fr(314159265358979323847, 10 ** 20),
              lambda: arb.pi())
    E = Atom("(Real.exp 1)", "enc_e", Fr(27182818283, 10 ** 10), Fr(27182818286, 10 ** 10), lambda: arb.const_e())
    GAM = Atom("Real.eulerMascheroniConstant", "enc_gamma", Fr(1, 2), Fr(2, 3), lambda: arb.const_euler())
    el, eh = Fr(27182818283, 10 ** 10), Fr(27182818286, 10 ** 10)
    EM2 = Atom("(Real.exp (-2))", "enc_exp_neg_two", 1 / eh ** 2, 1 / el ** 2, lambda: arb(-2).exp())
    fin = {k: v["final"] for k, v in eres.items()}
    ext = {
        "c8b": Atom("(c8bP 10000)", "enc_c8b", 0, fin["c8b"], lambda: A(fin["c8b"])),
        "chalf": Atom("(chalfP 10000)", "enc_chalf", 0, fin["chalf"], lambda: A(fin["chalf"])),
        "cT": Atom("(cTP 10000)", "enc_cT", 0, fin["cT"], lambda: A(fin["cT"])),
        "cg": Atom("(cgP 10000)", "enc_cg", 0, fin["cg"], lambda: A(fin["cg"])),
        "C2m": Atom("(C2mP 10000)", "enc_C2m", fin["C2m"], 1, lambda: A(fin["C2m"])),
        "cTheta": Atom("cTheta", "enc_cTheta", 0, Fr(5218659386, 10 ** 10), lambda: A(Fr(5218659386, 10 ** 10))),
        "ce": Atom("c_e", "enc_ce", 0, 1, lambda: A(1)),
        "cLambda": Atom("cLambda", "enc_cLambda", 0, 16, lambda: A(16)),
    }
    return PI, E, GAM, EM2, ext


def build(eres, a1_upper):
    PI, E, GAM, EM2, X = atoms(eres)
    D = []

    def d(name, expr, doc=""):
        x = Def(name, expr, doc)
        D.append(x)
        return x

    # parametreler
    lam = d("lam", Rat(Fr(667, 1250)), "λ = 667/1250")
    kap = d("kap", Rat(params.P()["kap"]), f"κ = {params.P()['kap']}")
    Nst = d("Nst", Rat(Fr(64670000000000)), "N_* = 64670000000000")
    X0 = d("X0", Rat(Fr(4 * 10 ** 18)), "X₀ = 4·10^18")
    # sabitler
    sqpi = d("sqpi", sqrt(PI), "√π")
    s2p = d("s2p", sqrt(2 / PI), "√(2/π)")
    sp2 = d("sp2", sqrt(PI / 2), "√(π/2)")
    invs2pi = d("invs2pi", 1 / sqrt(2 * PI), "(2π)^{-1/2}")
    n1 = d("n1", 1 / PI, "n₁ = 1/π")
    log2 = d("log2", log(2), "log 2")
    log3 = d("log3", log(3), "log 3")
    lep = d("lep", log(E + 2 / PI), "log(e + 2/π)")
    f1 = d("f1", mx(1, X["ce"]), "f₁ = max(1, c_e)")
    cL11 = d("cL11", X["cLambda"] + log(PI) + PI / 2 + Fr(76, 27), "c_{L11} = c_Λ + log π + π/2 + 76/27")
    # N_* ile ilgili
    sqN = d("sqN", sqrt(Nst), "√N_*")
    N14 = d("N14", sqrt(sqN), "N_*^{1/4}")
    N34 = d("N34", N14 ** 3, "N_*^{3/4}")
    iNs = d("iNs", 1 / sqN, "N_*^{-1/2}")
    kapm = d("kapm", kap - iNs, "κ₋ = κ − N_*^{-1/2}")
    L = d("L", log(Nst), "L = log N_*")
    ll = d("ll", L + log(lam), "ℓ_λ = L + log λ  (form B3)")
    Lk = d("Lk", L / 2 + log(kap), "L/2 + log κ  (form B4)")
    lm = d("lm", 1 + ll, "1 + ℓ_λ  (form B5)")
    ln_ = d("ln", 1 + L + log(2 * kap * kap / PI), "1 + L + log(2κ²/π)  (form B6)")
    Ash = d("Ash", L / 2 + log(2 * PI * lam / kapm + iNs), "𝒜^♯  (form B7)")
    Esh = d("Esh", L / 2 + log(PI * lam / kapm + (E + 1) * iNs), "ℰ^♯  (form B8)")
    Psh = d("Psh", L / 2 + log(PI * lam / kapm + iNs), "𝒫^♯  (form B9)")
    Lsh = d("Lsh", L / 2 + log((E + 1) * kap + PI * lam / kapm), "ℒ^♯  (form B10)")
    Pa = d("Pa", L / 2 + log(2 * PI * lam / kap + iNs), "𝒫_a  (form B11)")
    lB2 = d("lB2", L + log(lam / 2), "L + log(λ/2)  (form B2)")
    w = d("w", 1 / (lam * sqN) + PI / kapm, "w_* = 1/(λ√N) + π/κ₋")
    Th = d("Th", Lk * ll / log2 + X["cTheta"] * Lk, "Θ^♯ = (L/2+log κ)ℓ_λ/log 2 + c_Θ(L/2+log κ)")
    aJ = d("aJ", log3 + cL11, "log 3 + c_{L11}")
    # fonksiyonlar
    Jsh = Fn("Jsh", ["Aq", "Pp"],
             lambda Aq, Pp: invs2pi * (Aq * (4 + 2 / E + Pp) + Pp ** 2 / 2 + Pp / E + 2 / E),
             "J^♯(A, P) = (2π)^{-1/2}(A(4 + 2/e + P) + P²/2 + P/e + 2/e)")
    a1n = Fn("a1n", ["n"], lambda n: sqpi * n + s2p * (n1 * lep + n1 + n / E),
             "𝔞_{1,n} = √π n + √(2/π)(n₁ log(e+2/π) + n₁ + n/e)")
    z1n = Fn("z1n", ["n"], lambda n: sqpi * n + 2 * s2p * (n1 * lep + n1 + n / E),
             "𝔷_{1,n} = √π n + 2√(2/π)(n₁ log(e+2/π) + n₁ + n/e)")
    cAf = Fn("cAf", ["n"], lambda n: sqpi * n + s2p * n1, "c_A(n) = √π n + √(2/π) n₁")
    # girdiler
    V = {k: Var(k, 0, v) for k, v in HYP.items()}
    V["a1"] = Var("a1", 0, a1_upper)
    n0D1, n0z, a1, a0, z0, J10 = (V[k] for k in ("n0D1", "n0z", "a1", "a0", "z0", "J10"))
    cA = d("cA", cAf(n0D1), "c_A = √π n₀^{D1} + √(2/π) n₁")
    cZ = d("cZ", sqpi * n0D1 + 2 * s2p * n1, "c_Z = √π n₀^{D1} + 2√(2/π) n₁")
    n0v = d("n0v", mx(n0D1, n0z), "n₀^∨ = max(n₀^{D1}, n₀^ζ)")
    zv = d("zv", z1n(n0v), "𝔷_{1,n₀^∨}")
    Rsh = Fn("Rsh", ["l"], lambda l: f1 + cZ * l + zv + Jsh(l + aJ, 0),
             "ℛ^♯(ℓ) = f₁ + c_Z ℓ + 𝔷_{1,n₀^∨} + J^♯(ℓ + log 3 + c_{L11}, 0)", usesI=True)
    # s
    sig_br = d("sig_br", sqrt(kap) * N14 * (Rsh(Lk) + ll + PI / 2 + Th))
    sig_J = d("sig_J", sqrt(kap / lam + 2 * PI / kap) / N14 * Jsh(Lk + aJ, Pa))
    sig_gap = d("sig_gap", kap / PI * sqN * (1 + Lk / log2))
    sigS = d("sigS", sig_br + sig_J + Th + sig_gap, "σ_S^♯(N_*)")
    s = d("s", a1 + a0 / L + sigS / (N34 * L), "𝔰^♯ = a₁ + a₀/L + σ_S^♯/(N^{3/4} L)")
    # i
    d0 = d("d0", f1 + z0 + 2 * J10, "𝖽₀ = f₁ + 𝗓₀ + 2𝒥₁(0)")
    R1 = d("R1", f1 + z0 + J10, "ℛ₁ = f₁ + 𝗓₀ + 𝒥₁(0)")
    eA1 = d("eA1", sqrt(lam * Nst / 2) * (4 / E + z0 * (3 * lB2 + 1 / E)) + 2 * sqrt(2) * z0 / E
            + d0 * (3 * lB2 + 1 / E) + 2 * d0 / E * sqrt(2 / (lam * Nst)) + 2 + X["ce"], "ε_{A1}^♯")
    a1z = d("a1z", a1n(n0z), "𝔞_{1,n₀^ζ}")
    XZ = d("XZ", 3 * a1z * X["c8b"] / PI * sqrt(lam * Nst) * (1 + Lk)
           + 2 * X["chalf"] * lam / sqrt(kapm) * N34 * (n1 * Esh + n1 + n0z / E), "𝒳_Z^♯")
    h1 = d("h1sh", R1 + sqrt(w) / N14 * Jsh(aJ, Psh), "𝔥₁^♯")
    Xh = d("Xh", X["c8b"] / PI * Ash * (1 + Lk) * (Th + h1), "𝒳_h^♯")
    XT = d("XT", X["c8b"] / PI * Ash * kap * sqN * (ll + X["cTheta"] * Lk), "𝒳_Θ^♯")
    eI = d("eI", eA1 + lam * sqN / (8 * kapm) + 2 * XZ + 2 * Xh + 2 * XT, "ε_I^♯")
    i0 = d("i0", lam / 2 * (log(lam / (2 * kapm)) - 2 * GAM - Fr(1, 4)) + X["c8b"] * kap * kap / PI ** 2, "i₀")
    i_ = d("i", lam / 4 + pos(i0) / L + eI / (Nst * L), "𝔦^♯ = λ/4 + i₀⁺/L + ε_I^♯/(N L)")
    # j
    ash = d("ash", cA * Lk + a1n(n0v))
    lsh = d("lsh", n1 * Lsh + n1 + n0v / E)
    JZ = d("JZ", 2 * lam ** 2 * Nst ** 2 / PI * X["c8b"] * (1 + Lk) * (ash + sqpi * lsh * sqrt(Ash)) ** 2, "J_Z^♯")
    hQ = d("hQ", Rsh(Lk) + ll + PI / 2 + sqrt(w) / N14 * Jsh(Lk + aJ, Psh) + 2 * Th, "𝔥_Q^♯")
    JH = d("JH", lam * Nst / 2 * X["c8b"] * (1 + Lk) * hQ ** 2, "J_H^♯")
    cTg = d("cTg", X["cT"] ** 2 * X["cg"], "c_T² c_g")
    B1 = d("B1", 4 * cTg / (kapm ** 2 * Nst) * (lam * Nst) ** 3
           * (EM2 * lm ** 3 + Fr(15, 8) * lm ** 2 * (lm + 3)), "B₁^♯")
    B2 = d("B2", 2 * cTg * kap ** 4 * Nst ** 2 / PI ** 5 * (14 * ln_ ** 3 + 12 * ln_ ** 2 + 24 * ln_ + 24), "B₂^♯")
    den = d("den", N14 ** 5 * L * sqrt(L), "N^{5/4} L^{3/2}")
    j_ = d("j", 2 * sqrt(JZ) / den + 2 * sqrt(JH) / den, "𝔧^♯")
    b_ = d("b", sqrt(B1) / den + sqrt(B2) / den, "𝔟^♯")
    Kp = d("Kp", (s * sqrt(i_) + j_ + b_) ** 2, "K⁺_* = (𝔰^♯ √𝔦^♯ + 𝔧^♯ + 𝔟^♯)²")
    # eta, F2, N-terimi
    g = d("gP6", 2 * log(4) * sqN * L + 4 * cbrt(Nst) * L ** 2, "g(N_*) = 2 log 4 √N log N + 4 N^{1/3} log² N")
    eta = d("eta", g / (2 * X["C2m"] * Nst), "η_* = g(N_*)/(2 C₂⁻ N_*)")
    F2 = d("F2", 1 / X["C2m"] ** 2, "F2 = 1/(C₂⁻)²")
    Nterm = d("Nterm", Nst / (2 * sqrt(X0) * log(X0) ** 3), "N_*/(2 X₀^{1/2} (log X₀)³)")
    # Lemma U, a_1
    cB = d("cB", sp2 * n1, "c_B = √(π/2) n₁")
    cbar = d("cbar", 2 * PI * lam / (kapm * kapm), "c̄ = 2πλ/κ₋²")
    skl = d("skl", sqrt(kap * lam), "√(κλ)")
    fns = [Jsh, a1n, z1n, cAf, Rsh]
    forms = {"B1": L, "B2": lB2, "B3": ll, "B4": Lk, "B5": lm, "B6": ln_, "B7": Ash, "B8": Esh, "B9": Psh,
             "B10": Lsh, "B11": Pa}
    return D, fns, V, forms, dict(PI=PI, E=E, cAf=cAf, sqpi=sqpi, s2p=s2p, n1=n1)


# ------------------------------------------------------------------ Lean yazimi
def lean_defs(D, fns):
    L = ["import Goldbach.Cert.EulerProducts", "import Goldbach.Cert.Series", "",
         "/-!", "# K⁺_*, η_*, F2, N-term — definitions (Phase 5, step 2a) — GENERATED by",
         "`code/numerics/lean_certs/gen_sharp.py`; do not edit by hand.", "",
         "Each definition mirrors one line of `sharp()`, `eta_star()`, `X0_term()` of",
         "`code/numerics/C_4d.py` (formulas: `code/notes/lemmas_4c_part3.md` §9.1, §9.2, §5R), in the",
         "same order of operations. Constants: `c8bP 10000`, `chalfP 10000`, `cTP 10000`, `cgP 10000`,",
         "`C2mP 10000` (`EulerProducts.lean`), `cTheta`, `c_e`, `cLambda` (`Series.lean`).",
         "The quantities certified by the box/quadrature evaluator of step 2b",
         "(`n₀^{D1}`, `n₀^ζ`, `a₀`, `𝗓₀`, `𝒥₁(0)`) and `a₁` enter through the structure `Inputs`.",
         "-/", "", "namespace Goldbach.Cert.Sharp", "", "open Goldbach.Cert", "",
         "/-- Inputs of the `K⁺_*` formula certified elsewhere (`a₁`: `LemmaUa1.lean`; the others:",
         "step 2b box/quadrature certificates). -/",
         "structure Inputs where", "  n0D1 : ℝ", "  n0z : ℝ", "  a1 : ℝ", "  a0 : ℝ", "  z0 : ℝ", "  J10 : ℝ", ""]
    emitted = set()

    def emit_fn(f):
        args = " ".join(f"({p} : ℝ)" for p in f.params)
        pre = "(I : Inputs) " if f.usesI else ""
        L.append(f"/-- {f.doc} -/" if f.doc else "")
        L.append(f"noncomputable def {f.name} {pre}{args} : ℝ :=\n  {f.body.lean()}\n")

    fn_after = {"aJ": ["Jsh", "a1n", "z1n", "cAf"], "zv": ["Rsh"]}
    fmap = {f.name: f for f in fns}
    for x in D:
        pre = "(I : Inputs) " if x.needsI() else ""
        doc = f"/-- {x.doc} -/" if x.doc else f"/-- `{x.name}` (C_4d.py `sharp`). -/"
        L.append(doc)
        L.append(f"noncomputable def {x.name} {pre}: ℝ :=\n  {x.expr.lean()}\n")
        for fn in fn_after.get(x.name, []):
            emit_fn(fmap[fn])
            emitted.add(fn)
    assert emitted == set(fmap)
    L.append("end Goldbach.Cert.Sharp\n")
    return "\n".join(L)


def lean_bounds(D, V):
    L = ["import Goldbach.Cert.SharpDefs", "", "/-!",
         "# K⁺_*, η_*, F2, N-term — enclosures (Phase 5, step 2a) — GENERATED by",
         "`code/numerics/lean_certs/gen_sharp.py`; do not edit by hand.", "",
         "`enc_<name>` : rational enclosure `Enc <name> lo hi`, obtained by propagating enclosures",
         "through the definition (`Goldbach/Cert/Enc.lean`; every side condition is a rational",
         "inequality closed by `norm_num`). Definitions depending on `I : Inputs` assume",
         "`I.Bounds` (upper bounds of the step-2b quantities and of `a₁`).", "-/", "",
         "namespace Goldbach.Cert.Sharp", "", "open Goldbach.Cert Real", "",
         "/-- Hypotheses on the inputs: `0 ≤ x ≤ u_x`. Values: the Lean-proved step-2b bounds",
         "(`Goldbach.Cert.Box`: `n₀^{D1} = 372453/500000`, `n₀^ζ = 3091053/500000` (N07, N08),",
         f"`a₀ ≤ {params.P()['A0']}`, `𝗓₀ ≤ 77/4`, `𝒥₁(0) ≤ 1029/1000 + 1017/1000 · c_{{L11}}` with the upper end of",
         "`enc_cL11`); `a₁` from `LemmaUa1.lean`. For the final inputs they are discharged in Lean",
         "(`C_le_C_A`, `Compose.lean`; `Goldbach.Cert.Estar.Ifin_bounds`, `EstarForms.lean`). -/",
         "structure Inputs.Bounds (I : Inputs) : Prop where"]
    for k in ("n0D1", "n0z", "a1", "a0", "z0", "J10"):
        L.append(f"  {k} : Enc I.{k} 0 {R(V[k].hi)}")
    L.append("")
    for x in D:
        P = Prover()
        lo, hi, t = P.enc(x.expr)
        x.lo, x.hi = lo, hi
        if x.needsI():
            head = f"theorem enc_{x.name} (I : Inputs) (hI : I.Bounds) : Enc ({x.name} I) {R(lo)} {R(hi)} := by"
        else:
            head = f"theorem enc_{x.name} : Enc {x.name} {R(lo)} {R(hi)} := by"
        L.append(head)
        L.extend(P.lines)
        L.append(f"  exact {t}\n")
    L.append("end Goldbach.Cert.Sharp\n")
    return "\n".join(L)


# ------------------------------------------------------------------ a_1 parcalari (Lemma U, phi_1)
def a1_pieces(alpha, beta, Cbar, delta=Fr(1, 10 ** 9)):
    """M ve parcalar: (alpha + beta u)^2 <= (M^2/s)(1 + u t) her parcanin iki ucunda."""
    al, be = A(alpha), A(beta)
    um = None
    D1 = al * al - 8 * be * be
    cands = [arb(0), A(Cbar)]
    if D1 > 0:
        um = (al - D1.sqrt()) / (2 * be)
        if um > 0 and um < A(Cbar):
            cands.append(um)

    def g(u):
        return (al + be * u) / (1 + u * u).root(4)
    gmax = max((g(u) for u in cands), key=lambda v: float(v.mid()))
    M = rnd_up(dsl.arb_fr(gmax.upper()) * (1 + delta), 12)

    def ok(u0, u1):
        t = rnd_dn((u0 + u1) / 2, 8)
        sv = sqrt_up(1 + t * t, 20)
        K = M * M / sv
        for u in (u0, u1):
            if (alpha + beta * u) ** 2 > K * (1 + u * t):
                return None
        return t, sv

    pieces = []
    stack = [(Fr(0), Cbar)]
    while stack:
        u0, u1 = stack.pop()
        r = ok(u0, u1)
        if r is None:
            assert u1 - u0 > Fr(1, 10 ** 9), "a1 parca bolme siniri"
            m = rnd_dn((u0 + u1) / 2, 10)
            if not (u0 < m < u1):
                m = (u0 + u1) / 2
            stack.append((m, u1))
            stack.append((u0, m))
        else:
            pieces.append((u0, u1, r[0], r[1]))
    pieces.sort()
    return M, pieces, {"u_minus": float(um.mid()) if um is not None else None,
                       "g_at_um": float(g(um).mid()) if um is not None else None,
                       "g_at_cbar": float(g(A(Cbar)).mid())}


def lean_a1(Dmap, fnmap, M, pieces, alpha, beta, A_hi, B_hi, C_hi, skl_hi, a1_upper, n0U, cA_lines, cA_lohi):
    L = ["import Goldbach.Cert.SharpBounds", "", "/-!",
         "# Lemma U: certificate of `a₁` (FAZ5_PLAN N25) — GENERATED by",
         "`code/numerics/lean_certs/gen_sharp.py`; do not edit by hand.", "",
         "`φ₁(u) = (c_A + c_B(1+u))(1+u²)^{-1/4}` on `[0, c̄]`, `c̄ = 2πλ/κ₋²`,",
         "`a₁ = √(κλ)/2 · sup_{[0,c̄]} φ₁` (`code/numerics/C_4d.py` `lemma_U`; `lemmas_4c_part3.md` §5R).",
         "Certificate: for `u` in a piece `[u₀, u₁]` with tangent point `t` and `s ≥ √(1+t²)`,",
         "`1 + ut ≤ s√(1+u²)` (Cauchy–Schwarz) and the convex quadratic",
         "`(α + βu)² − (M²/s)(1 + ut)` is `≤ 0` on the piece iff it is at both ends (two `norm_num`",
         f"checks per piece; {len(pieces)} pieces). `α, β` are rational upper bounds of `c_A + c_B` and `c_B`",
         "(for `0 ≤ n₀^{D1} ≤ " + str(n0U) + "`).", "-/", "",
         "namespace Goldbach.Cert.Sharp", "", "open Goldbach.Cert Real", "",
         "/-- `φ₁(n; u) = (c_A(n) + c_B (1 + u)) · (1+u²)^{-1/4}`. -/",
         "noncomputable def phi1 (n u : ℝ) : ℝ :=",
         "  (cAf n + cB * (1 + u)) * (1 / Real.sqrt (Real.sqrt (1 + u * u)))", "",
         "/-- `a₁(n) = √(κλ) · sup_{u ∈ [0, c̄]} φ₁(n; u) / 2`. -/",
         "noncomputable def a1Val (n : ℝ) : ℝ := skl * sSup (phi1 n '' Set.Icc 0 cbar) / 2", "",
         """/-- One piece of the certificate. -/
theorem phi_piece_le {α β M s t u0 u1 num u : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hst : 1 + t ^ 2 ≤ s ^ 2)
    (hnum0 : 0 ≤ num) (hnum : num ≤ α + β * u) (hu0 : u0 ≤ u) (hu1 : u ≤ u1)
    (h0 : (α + β * u0) ^ 2 ≤ M ^ 2 / s * (1 + u0 * t))
    (h1 : (α + β * u1) ^ 2 ≤ M ^ 2 / s * (1 + u1 * t)) :
    num * (1 / Real.sqrt (Real.sqrt (1 + u * u))) ≤ M := by
  set K := M ^ 2 / s with hK
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg M) hs.le
  -- convexity: the quadratic is ≤ 0 between the two ends
  have hconv : (α + β * u) ^ 2 ≤ K * (1 + u * t) := by
    rcases eq_or_lt_of_le (hu0.trans hu1) with heq | hlt
    · have : u = u0 := le_antisymm (heq ▸ hu1) hu0
      rw [this]; exact h0
    · have hid : (u1 - u0) * ((α + β * u) ^ 2 - K * (1 + u * t)) =
          (u1 - u) * ((α + β * u0) ^ 2 - K * (1 + u0 * t)) +
          (u - u0) * ((α + β * u1) ^ 2 - K * (1 + u1 * t)) -
          β ^ 2 * (u - u0) * (u1 - u) * (u1 - u0) := by ring
      have hA : (u1 - u) * ((α + β * u0) ^ 2 - K * (1 + u0 * t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hB : (u - u0) * ((α + β * u1) ^ 2 - K * (1 + u1 * t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hC : 0 ≤ β ^ 2 * (u - u0) * (u1 - u) * (u1 - u0) := by
        have := sq_nonneg β
        have h2 : 0 ≤ u - u0 := by linarith
        have h3 : 0 ≤ u1 - u := by linarith
        have h4 : 0 ≤ u1 - u0 := by linarith
        positivity
      have hpos : 0 < u1 - u0 := by linarith
      have : (u1 - u0) * ((α + β * u) ^ 2 - K * (1 + u * t)) ≤ 0 := by linarith
      have := (mul_nonpos_iff.1 this)
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · linarith
  set r := Real.sqrt (1 + u * u) with hr
  have hr2 : r ^ 2 = 1 + u * u := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by
    rw [hr, Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
  -- Cauchy–Schwarz: 1 + u t ≤ s r
  have hcs : 1 + u * t ≤ s * r := by
    by_contra hc
    push_neg at hc
    have hsr : 0 ≤ s * r := mul_nonneg hs.le hr0
    have h1' : (s * r) ^ 2 < (1 + u * t) ^ 2 := by nlinarith
    have h2' : (1 + u * t) ^ 2 ≤ (1 + u * u) * (1 + t ^ 2) := by nlinarith [sq_nonneg (u - t)]
    have h3' : (1 + u * u) * (1 + t ^ 2) ≤ (1 + u * u) * s ^ 2 :=
      mul_le_mul_of_nonneg_left hst (by nlinarith)
    have h4' : (s * r) ^ 2 = (1 + u * u) * s ^ 2 := by rw [mul_pow, hr2]; ring
    linarith
  have hKs : K * s = M ^ 2 := by rw [hK]; field_simp
  have hsq : num ^ 2 ≤ M ^ 2 * r := by
    have e1 : num ^ 2 ≤ (α + β * u) ^ 2 := pow_le_pow_left₀ hnum0 hnum 2
    have e2 : K * (1 + u * t) ≤ K * (s * r) := mul_le_mul_of_nonneg_left hcs hK0
    have e3 : K * (s * r) = M ^ 2 * r := by rw [← mul_assoc, hKs]
    linarith
  set q := Real.sqrt r with hq
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hle : num ≤ M * q := by
    by_contra hc
    push_neg at hc
    have hMq : 0 ≤ M * q := mul_nonneg hM hq0.le
    have : (M * q) ^ 2 < num ^ 2 := by nlinarith
    rw [mul_pow, hq2] at this
    linarith
  rw [mul_one_div, div_le_iff₀ hq0]
  exact hle
"""]
    # cA(n) enc
    L.append(f"/-- Enclosure of `c_A(n)` for `0 ≤ n ≤ {n0U}`. -/")
    L.append(f"theorem enc_cAf_n (n : ℝ) (hn : Enc n 0 {R(n0U)}) : Enc (cAf n) {R(cA_lohi[0])} {R(cA_lohi[1])} := by")
    L.extend(cA_lines)
    L.append("")
    L.append(f"theorem phi1_le (n : ℝ) (hn : Enc n 0 {R(n0U)}) (u : ℝ) (hu : u ∈ Set.Icc 0 cbar) :")
    L.append(f"    phi1 n u ≤ {R(M)} := by")
    L.append("  have hA := enc_cAf_n n hn")
    L.append("  have hB := enc_cB")
    L.append("  have hC := enc_cbar")
    L.append("  obtain ⟨hu0, hu1⟩ := hu")
    L.append(f"  have huC : u ≤ {R(C_hi)} := hu1.trans hC.2")
    L.append("  have hnum0 : 0 ≤ cAf n + cB * (1 + u) :=")
    L.append("    add_nonneg (le_trans (by norm_num) hA.1) (mul_nonneg (le_trans (by norm_num) hB.1) (by linarith))")
    L.append(f"  have hnum : cAf n + cB * (1 + u) ≤ {R(alpha)} + {R(beta)} * u := by")
    L.append(f"    have e1 : cB * (1 + u) ≤ {R(B_hi)} * (1 + u) := mul_le_mul_of_nonneg_right hB.2 (by linarith)")
    L.append("    have e2 := hA.2")
    L.append("    nlinarith")
    L.append("  unfold phi1")
    n = len(pieces)
    for k, (u0, u1, t, sv) in enumerate(pieces):
        app = (f"phi_piece_le (α := {R(alpha)}) (β := {R(beta)}) (M := {R(M)}) (s := {R(sv)}) (t := {R(t)}) "
               f"(u0 := {R(u0)}) (u1 := {R(u1)}) (by norm_num) (by norm_num) (by norm_num) hnum0 hnum")
        lo_h = "hu0" if k == 0 else f"hp{k - 1}.le"
        if k == 0:
            lo_h = "(by linarith)"
        if k < n - 1:
            L.append(f"  rcases le_or_gt u {R(u1)} with hq{k} | hp{k}")
            L.append(f"  · exact {app} {lo_h} hq{k} (by norm_num) (by norm_num)")
        else:
            L.append(f"  · exact {app} {lo_h} huC (by norm_num) (by norm_num)")
    L.append("")
    L.append(f"""theorem phi1_nonneg (n : ℝ) (hn : Enc n 0 {R(n0U)}) (u : ℝ) (hu : 0 ≤ u) : 0 ≤ phi1 n u := by
  have hA := enc_cAf_n n hn
  have hB := enc_cB
  unfold phi1
  apply mul_nonneg
  · exact add_nonneg (le_trans (by norm_num) hA.1) (mul_nonneg (le_trans (by norm_num) hB.1) (by linarith))
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

theorem sSup_phi1_le (n : ℝ) (hn : Enc n 0 {R(n0U)}) :
    sSup (phi1 n '' Set.Icc 0 cbar) ≤ {R(M)} := by
  have hC := enc_cbar
  apply csSup_le
  · exact ⟨phi1 n 0, 0, ⟨le_rfl, le_trans (by norm_num) hC.1⟩, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    exact phi1_le n hn u hu

theorem sSup_phi1_nonneg (n : ℝ) (hn : Enc n 0 {R(n0U)}) : 0 ≤ sSup (phi1 n '' Set.Icc 0 cbar) := by
  have hC := enc_cbar
  have hbdd : BddAbove (phi1 n '' Set.Icc 0 cbar) := by
    refine ⟨{R(M)}, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact phi1_le n hn u hu
  have hmem : phi1 n 0 ∈ phi1 n '' Set.Icc 0 cbar := ⟨0, ⟨le_rfl, le_trans (by norm_num) hC.1⟩, rfl⟩
  exact le_trans (phi1_nonneg n hn 0 le_rfl) (le_csSup hbdd hmem)

/-- **N25 (Lemma U, `a₁`)**: `0 ≤ a₁(n) ≤ {a1_upper}` for `0 ≤ n ≤ {n0U}`. -/
theorem enc_a1Val (n : ℝ) (hn : Enc n 0 {R(n0U)}) : Enc (a1Val n) 0 {R(a1_upper)} := by
  have hS0 := sSup_phi1_nonneg n hn
  have hS := sSup_phi1_le n hn
  have hk := enc_skl
  unfold a1Val
  constructor
  · have : 0 ≤ skl := le_trans (by norm_num) hk.1
    positivity
  · have h1 : skl * sSup (phi1 n '' Set.Icc 0 cbar) ≤ {R(skl_hi)} * {R(M)} :=
      mul_le_mul hk.2 hS hS0 (by norm_num)
    have h2 : skl * sSup (phi1 n '' Set.Icc 0 cbar) / 2 ≤ {R(skl_hi)} * {R(M)} / 2 := by linarith
    exact h2.trans (by norm_num)

end Goldbach.Cert.Sharp
""")
    return "\n".join(L)


A0DOC_TXT = {
    "rev1": ("`a₀ = (κλ)^{1/2} max{ sup_{[0,c̄]} φ₀⁺, curve entry }` (Lemma U (Rev. 1), `lemmas_4c_part3.md` §5R;\n"
             "`C_4d.py` `lemma_U`), with `φ₀`, the curve entry `curve0` and `c̄` of `Goldbach.Cert.Box`."),
    "natural": ("`a₀ = a₀♮ = (κλ)^{1/2} max{ sup_{[0,c̄]} (φ₀♮)⁺, curve entry a₀^{♮,curve} }` (Lemma U♮,\n"
                "`lemmas_4c_part4.md` §4; `C_4d_A6sharp.py` `lemma_U_sharp`), with `φ₀♮` (`Box.phi0`), the curve\n"
                "entry `Box.curve0` and `c̄` of `Goldbach.Cert.Box` (`BoxLemmaU.lean`, Sürüm 1.3)."),
}


def lean_compose(D, V, forms, a1_upper, Ctot, parts):
    Dm = {x.name: x for x in D}
    F = lambda n: (Dm[n].lo, Dm[n].hi)  # noqa: E731
    eta_hi = Dm["eta"].hi
    L = ["import Goldbach.Cert.LemmaUa1", "import Goldbach.Cert.Prototype", "import Goldbach.TheoremA",
         "import Goldbach.Cert.BoxLemmaU", "import Goldbach.Cert.Quadrature", "",
         "/-!", "# Composition of the boxed C formula (Phase 5, step 2a) — GENERATED by",
         "`code/numerics/lean_certs/gen_sharp.py`; do not edit by hand.", "",
         "`C = F1 · F2 · (1 − η_*)^{-2} · F3 · K⁺_* + N_*/(2X₀^{1/2}(log X₀)³)`",
         "(`Goldbach.Cert.C_formula`, `lemmas_4c_part3.md` §9.2) with",
         "* `F1 = F1(207/50)`, `F3 = 1/m_b(207/50, 667/1250)` (step 1, `Prototype.lean`),",
         "* `F2 = 1/(C₂⁻)²`, `η_*`, N-term, `K⁺_*` from `SharpDefs.lean` (`P = 10^4` Euler products,",
         "  `c_Θ`, `c_e`, `c_Λ` of `Series.lean`),",
         "* `a₁ = a1Val n₀^{D1}` (Lemma U, `LemmaUa1.lean`),",
         "* the step-2b quantities `n₀^{D1}, n₀^ζ, a₀, 𝗓₀, 𝒥₁(0)` through `Inputs.Bounds` (their Lean-proved",
         "  step-2b upper bounds, `SharpBounds.lean`); for the final inputs these hypotheses are discharged",
         "  in Lean (`C_le_C_A` below; `Goldbach.Cert.Estar.Ifin_bounds`, step 2c).",
         "  Not in Lean (paper only): `c_{8b}, c_{1/2}, c_T, c_g` are their `P = 10^4` majorants (Lemmas",
         "  A4(e), L8(b)). `C₂⁻ ≤ C₂` (P5(c)): in Lean, `Goldbach.Elementary.C2m_le_C2`.",
         f"Conclusion: `C ≤ {params.P()['CA']} = C_A` ({params.P()['label']}). Also: parameter conditions (C1)–(C4), (C7) and",
         "(E*)(i) (the base forms B1–B11 are positive at `L_* = log N_*`).", "-/", "",
         "namespace Goldbach.Cert.Sharp", "", "open Goldbach.Cert Real", ""]
    U = {k: V[k].hi for k in V}
    A0DOC = A0DOC_TXT[params.P()["a0_formula"]]
    L.append(f"""/-- Inputs built from the step-2b quantities, with `a₁ = a1Val n₀^{{D1}}`. -/
noncomputable def inputsOf (n0D1 n0z a0 z0 J10 : ℝ) : Inputs :=
  ⟨n0D1, n0z, a1Val n0D1, a0, z0, J10⟩

theorem inputsOf_bounds {{n0D1 n0z a0 z0 J10 : ℝ}}
    (h_n0D1 : Enc n0D1 0 {R(U['n0D1'])}) (h_n0z : Enc n0z 0 {R(U['n0z'])})
    (h_a0 : Enc a0 0 {R(U['a0'])}) (h_z0 : Enc z0 0 {R(U['z0'])}) (h_J10 : Enc J10 0 {R(U['J10'])}) :
    (inputsOf n0D1 n0z a0 z0 J10).Bounds :=
  ⟨h_n0D1, h_n0z, enc_a1Val n0D1 h_n0D1, h_a0, h_z0, h_J10⟩

/-- The rational composition: with the certified upper bounds the boxed formula is
`≤ {Ctot}` (`≈ {float(Ctot):.12f}`) and `≤ {params.P()['CA']}`. -/
theorem C_formula_bounds_le :
    C_formula (196646464807 / 100000000000) {R(F('F2')[1])} {R(eta_hi)} (1000000000000 / 94247443667)
      {R(F('Kp')[1])} {R(F('Nterm')[1])} ≤ {R(Ctot)} := by
  unfold C_formula
  norm_num

/-- **Main certificate of step 2a.** Under the explicit hypotheses on the step-2b quantities
(`0 ≤ n₀^{{D1}} ≤ {U['n0D1']}`, `0 ≤ n₀^ζ ≤ {U['n0z']}`, `0 ≤ a₀ ≤ {U['a0']}`,
`0 ≤ 𝗓₀ ≤ {U['z0']}`, `0 ≤ 𝒥₁(0) ≤ {U['J10']}`), the boxed formula of `lemmas_4c_part3.md` §9.2,
with every other ingredient certified in Lean, is `≤ C_A = {params.P()['CA']}`. -/
theorem C_le_C_A_of_step2b {{n0D1 n0z a0 z0 J10 : ℝ}}
    (h_n0D1 : Enc n0D1 0 {R(U['n0D1'])}) (h_n0z : Enc n0z 0 {R(U['n0z'])})
    (h_a0 : Enc a0 0 {R(U['a0'])}) (h_z0 : Enc z0 0 {R(U['z0'])}) (h_J10 : Enc J10 0 {R(U['J10'])}) :
    C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))
      (Kp (inputsOf n0D1 n0z a0 z0 J10)) Nterm ≤ Goldbach.C_A := by
  have hI := inputsOf_bounds h_n0D1 h_n0z h_a0 h_z0 h_J10
  have hK := enc_Kp _ hI
  have hF2 := enc_F2
  have heta := enc_eta
  have hN := enc_Nterm
  have hF1pos : 0 ≤ F1 (207 / 50) := by
    have hb : (0 : ℝ) ≤ 207 / 50 := by norm_num
    have hrw := rpow_neg_half hb
    have hs1 : (1 : ℝ) ≤ Real.sqrt (207 / 50) := by
      rw [Real.le_sqrt (by norm_num) hb]; norm_num
    have hle : 1 / Real.sqrt (207 / 50) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le one_pos hs1)]; exact hs1
    unfold F1
    rw [hrw]
    exact div_nonneg zero_le_one (by linarith)
  have hmb : (0 : ℝ) < m_b (207 / 50) (667 / 1250) := lt_of_lt_of_le (by norm_num) m_b_ge
  have hF3pos : 0 ≤ 1 / m_b (207 / 50) (667 / 1250) := (one_div_pos.2 hmb).le
  have h := C_formula_le hF1pos F1_le (hF2.nonneg (by norm_num)) hF2.2 (heta.nonneg (by norm_num)) heta.2
    (by norm_num) hF3pos F3_le (hK.nonneg (by norm_num)) hK.2 hN.2
  refine (h.trans C_formula_bounds_le).trans ?_
  unfold Goldbach.C_A
  norm_num

/-! ## Step 2b inputs (namespace `Goldbach.Cert.Box`, `{params.P()['box_src']}`) -/

/-- {A0DOC} -/
noncomputable def a0Val : ℝ :=
  Real.sqrt (Box.kapU * Box.lamU) *
    max (sSup ((fun u => max 0 (Box.phi0 u)) '' Set.Icc 0 Box.cbarU)) Box.curve0

theorem enc_a0Val : Enc a0Val 0 {R(U['a0'])} := by
  have hc0 : 0 ≤ Box.cbarU := by unfold Box.cbarU Box.lamU; have := Real.pi_pos; positivity
  have hs : 0 < Real.sqrt (Box.kapU * Box.lamU) := by
    apply Real.sqrt_pos.2; unfold Box.kapU Box.lamU; norm_num
  have hne : (max 0 (Box.phi0 0)) ∈ (fun u => max 0 (Box.phi0 u)) '' Set.Icc 0 Box.cbarU :=
    ⟨0, ⟨le_rfl, hc0⟩, rfl⟩
  have hub : ∀ y ∈ (fun u => max 0 (Box.phi0 u)) '' Set.Icc 0 Box.cbarU,
      y ≤ Box.A0 / Real.sqrt (Box.kapU * Box.lamU) := by
    rintro y ⟨u, hu, rfl⟩
    rw [le_div_iff₀ hs, mul_comm]
    exact Box.a0_segment_le hu.1 hu.2
  have hS : sSup ((fun u => max 0 (Box.phi0 u)) '' Set.Icc 0 Box.cbarU) ≤
      Box.A0 / Real.sqrt (Box.kapU * Box.lamU) := csSup_le ⟨_, hne⟩ hub
  have hS0 : 0 ≤ sSup ((fun u => max 0 (Box.phi0 u)) '' Set.Icc 0 Box.cbarU) :=
    le_trans (le_max_left _ _) (le_csSup ⟨_, hub⟩ hne)
  unfold a0Val
  constructor
  · exact mul_nonneg hs.le (le_trans hS0 (le_max_left _ _))
  · rw [mul_max_of_nonneg _ _ hs.le]
    apply max_le
    · have := mul_le_mul_of_nonneg_left hS hs.le
      rw [mul_div_cancel₀ _ hs.ne'] at this
      exact this.trans (by unfold Box.A0; norm_num)
    · exact Box.a0_curve_le.trans (by unfold Box.A0; norm_num)

theorem z0_nonneg : 0 ≤ Box.z0 := by
  unfold Box.z0
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (Box.mW0p_nonneg (le_of_lt ht)) (by linarith [Box.NplusZeta_nonneg t])

theorem J10_nonneg {{c : ℝ}} (hc : 0 ≤ c) : 0 ≤ Box.J10 c := by
  unfold Box.J10
  apply mul_nonneg (by positivity)
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  unfold Box.jInt
  have ht0 : (0 : ℝ) < t := ht
  have hl : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  exact div_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Main certificate of steps 2a + 2b.** With `n₀^{{D1}} = 372453/500000`, `n₀^ζ = 3091053/500000`
(`Box.n0D1`, `Box.n0Zeta`; hypothesis (G) proved as `Box.G_D1`, `Box.G_zeta`), `a₀ = a0Val`
(`Box.a0_segment_le`, `Box.a0_curve_le`), `𝗓₀ = Box.z0` (`Box.z0_le`), `𝒥₁(0) = Box.J10 c_{{L11}}`
(`Box.J10_le`), `a₁ = a1Val n₀^{{D1}}` (Lemma U, this step) and all other constants certified here,
the boxed formula is `≤ C_A = {params.P()['CA']}`. The theorem has no hypothesis; it bounds a real expression
only. (G_D1), (G_ζ) are separate theorems (packaged with this one in
`Goldbach.Cert.Estar.propKstar_numeric_full`); that `c_{{8b}}, c_{{1/2}}, c_T, c_g` may be replaced by
their `P = 10^4` majorants (Lemmas A4(e), L8(b)) is proved on paper only. `C₂⁻ ≤ C₂` (P5(c)): in Lean,
`Goldbach.Elementary.C2m_le_C2`. -/
theorem C_le_C_A : C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))
    (Kp (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11))) Nterm ≤ Goldbach.C_A := by
  have hc := enc_cL11
  have hc0 : 0 ≤ cL11 := le_trans (by norm_num) hc.1
  apply C_le_C_A_of_step2b
  · unfold Box.n0D1; exact ⟨by norm_num, by norm_num⟩
  · unfold Box.n0Zeta; exact ⟨by norm_num, by norm_num⟩
  · exact enc_a0Val
  · exact ⟨z0_nonneg, Box.z0_le.trans (by norm_num)⟩
  · exact ⟨J10_nonneg hc0, (Box.J10_le hc0).trans (by linarith [hc.2])⟩

/-! ## Parameter conditions (C1)–(C4), (C7) and (E*)(i) -/

/-- (C1) `λ > 0`, `κ > 0`, `b > 1`. -/
theorem cond_C1 : 0 < lam ∧ 0 < kap ∧ (1 : ℝ) < 207 / 50 := by
  unfold lam kap; norm_num

/-- (C2) `λ N_* ≥ 4`. -/
theorem cond_C2 : 4 ≤ lam * Nst := by
  unfold lam Nst; norm_num

/-- (C3a) `κ √N_* ≥ 2`. -/
theorem cond_C3a : 2 ≤ kap * sqN :=
  le_trans (by norm_num) (Enc.mul_nn enc_kap enc_sqN (by norm_num) (by norm_num) le_rfl le_rfl).1

/-- (C3b) `κ₋ = κ − N_*^{{-1/2}} > 0`, with the two-sided enclosure `enc_kapm`. -/
theorem cond_C3b : 0 < kapm := enc_kapm.pos (by norm_num)

/-- (C4a) `N_* ≥ e³`. -/
theorem cond_C4a : Real.exp 1 ^ 3 ≤ Nst := by
  have h := enc_e.2
  have : Real.exp 1 ^ 3 ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h 3
  unfold Nst
  linarith [show (27182818286 / 10 ^ 10 : ℝ) ^ 3 ≤ 64670000000000 by norm_num]

/-- (C4b) `η_* ≤ {eta_hi} < 1`. -/
theorem cond_C4b : eta ≤ {R(eta_hi)} ∧ eta < 1 :=
  ⟨enc_eta.2, lt_of_le_of_lt enc_eta.2 (by norm_num)⟩

/-- (C7) `X₀ ≥ N_*`. -/
theorem cond_C7 : Nst ≤ X0 := by
  unfold Nst X0; norm_num

/-- (E*)(i): the base forms B1–B11 are positive at `L_* = log N_*`. -/
theorem cond_Estar_i : 0 < L ∧ 0 < lB2 ∧ 0 < ll ∧ 0 < Lk ∧ 0 < lm ∧ 0 < ln ∧ 0 < Ash ∧ 0 < Esh ∧
    0 < Psh ∧ 0 < Lsh ∧ 0 < Pa :=
  ⟨enc_L.pos (by norm_num), enc_lB2.pos (by norm_num), enc_ll.pos (by norm_num),
   enc_Lk.pos (by norm_num), enc_lm.pos (by norm_num), enc_ln.pos (by norm_num),
   enc_Ash.pos (by norm_num), enc_Esh.pos (by norm_num), enc_Psh.pos (by norm_num),
   enc_Lsh.pos (by norm_num), enc_Pa.pos (by norm_num)⟩

/-- (N27) `i₀ < 0`, hence `i₀⁺ = 0`. -/
theorem cond_i0_neg : i0 < 0 := lt_of_le_of_lt enc_i0.2 (by norm_num)

end Goldbach.Cert.Sharp
""")
    return "\n".join(L)


# ------------------------------------------------------------------ ana giris
def generate(eres, outdir):
    # 1) a1 icin gecici bir ust sinirla (sonra degistirilir) yapi kur
    HYP["J10"] = Fr(1)
    HYP["a0"] = params.P()["A0"]
    D, fns, V, forms, at = build(eres, Fr(1))
    Dm = {x.name: x for x in D}
    # bagimsiz tanimlarin kapsamalari (I gerektirmeyenler) -- lean_bounds icinde de hesaplanir
    for x in D:
        if not x.needsI():
            P = Prover()
            x.lo, x.hi, _ = P.enc(x.expr)
    # cA(n) icin kapsama, n in [0, n0U]
    n0U = HYP["n0D1"]
    nvar = Var("n", 0, n0U)
    nvar.lean = lambda: "n"
    P = Prover()
    cAn = at["cAf"](nvar)
    # hipotez terimi 'hn'
    orig = P._enc

    def _enc(node):
        if node is nvar:
            return Fr(0), n0U, "hn"
        return orig(node)
    P._enc = _enc
    clo, chi, ct = P.enc(cAn)
    cA_lines = P.lines + [f"  exact {ct}"]
    B_hi, C_hi, skl_hi = Dm["cB"].hi, Dm["cbar"].hi, Dm["skl"].hi
    HYP["J10"] = J10_A + J10_B * Dm["cL11"].hi
    alpha, beta = chi + B_hi, B_hi
    M, pieces, info = a1_pieces(alpha, beta, C_hi)
    a1_upper = rnd_up(skl_hi * M / 2, 12)
    # 2) gercek a1 ust siniriyla yeniden kur
    D, fns, V, forms, at = build(eres, a1_upper)
    files = {}
    files["SharpDefs.lean"] = lean_defs(D, fns)
    files["SharpBounds.lean"] = lean_bounds(D, V)
    Dm = {x.name: x for x in D}
    files["LemmaUa1.lean"] = lean_a1(Dm, None, M, pieces, alpha, beta, chi, B_hi, C_hi, skl_hi, a1_upper, n0U,
                                     cA_lines, (clo, chi))
    # bilesim
    F1u, F3u = Fr(196646464807, 100000000000), Fr(1000000000000, 94247443667)
    F2u, etau, Ku, Nu = Dm["F2"].hi, Dm["eta"].hi, Dm["Kp"].hi, Dm["Nterm"].hi
    Cexact = F1u * F2u * (1 / (1 - etau) ** 2) * F3u * Ku + Nu
    Ctot = rnd_up(Cexact, 13)
    assert Ctot <= CA_TARGET()
    files["Compose.lean"] = lean_compose(D, V, forms, a1_upper, Ctot, None)
    bounds = {"a1": {"upper": str(a1_upper), "upper_float": float(a1_upper), "M_sup_phi1": str(M),
                     "M_float": float(M), "n_pieces": len(pieces), "alpha": str(alpha), "beta": str(beta),
                     "cbar_upper": str(C_hi), "skl_upper": str(skl_hi), "info": info},
              "C_composed_upper": str(Ctot), "C_composed_upper_float": float(Ctot),
              "C_composed_exact_from_bounds_float": float(Cexact),
              "params_version": params.P()["version"], "C_A": str(CA_TARGET()),
              ("margin_to_513_100" if params.P()["version"] == "1.1" else "margin_to_C_A"): float(CA_TARGET() - Ctot),
              "hypotheses_step2b": {k: str(v) for k, v in HYP.items()}}
    for x in D:
        bounds["def." + x.name] = {"lo": str(x.lo), "hi": str(x.hi), "lo_float": float(x.lo), "hi_float": float(x.hi)}
    return {"files": files, "bounds": bounds, "D": D, "V": V, "at": at, "hyp": HYP}
