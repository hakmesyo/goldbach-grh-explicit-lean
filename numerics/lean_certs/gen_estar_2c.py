"""Faz 5.2c: (E*)(ii) kapatma sertifikalari ureticisi.

Uretir (deterministik):
  * Goldbach/Cert/EstarForms.lean : 30 afin bicimin (B1..B11, M1..M19) egim s, sabit num ve c = num/s
    tanimlari; Phi(L) = s L + num = s (L + c) ozdeslikleri; Ifin girdileriyle s > 0 ve c >= c_lo
    (dsl.py Enc ispatlari; M6, M7, M10 elle).
  * Goldbach/Cert/EstarMono.lean  : C_4d.py build_Q'nun sembolik aynasi -> 6 Q'nun 46 monomu g_k;
    Q(N) = sum g_k ozdesligi (field_simp; ring), g_k = mono gamma a bc (rpow donusumu),
    A7_of_lower ile her monomun N >= N_* uzerinde azalanligi, Q'larin azalanligi.

Monom yapisi (Q, a, [(bicim, us)]) results/faz5_step2b/20261127-001110/cert_python.json (N10) ile
karsilastirilir; uyusmazlikta durur.

Calistirma (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/numerics/lean_certs/gen_estar_2c.py \
      --lean-dir code/lean/Goldbach/Cert --ref results/faz5_step2b/20261127-001110/cert_python.json \
      --out <run dir> --seed 0
"""
import argparse
import json
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dsl  # noqa: E402
from dsl import Atom, Prover, R, log, wrap  # noqa: E402
from flint import arb  # noqa: E402

L0 = 30  # L_* alt siniri (BoxEstar.LstarLo)

# ------------------------------------------------------------------ atomlar
IFIN = {"on": False}


class IAtom(Atom):
    """Atom whose Lean text depends on I (generic `I` in definitions, `Ifin` in proofs)."""

    def __init__(self, gen, fin, thm, lo, hi):
        super().__init__(gen, thm, lo, hi, lambda: dsl.A((Fr(lo) + Fr(hi)) / 2))
        self.gen, self.fin = gen, fin

    def lean(self):
        return self.fin if IFIN["on"] else self.gen


def A_(lean, thm, lo, hi):
    return Atom(lean, thm, lo, hi, lambda: dsl.A((Fr(lo) + Fr(hi)) / 2))


S = "Goldbach.Cert.Sharp."
PI = A_("Real.pi", "Goldbach.Cert.enc_pi", Fr(314159265358979323846, 10 ** 20), Fr(314159265358979323847, 10 ** 20))
E = A_("(Real.exp 1)", "Goldbach.Cert.enc_e", Fr(27182818283, 10 ** 10), Fr(27182818286, 10 ** 10))
f1 = A_("f1", S + "enc_f1", 1, 1)
cT = A_("cTheta", "enc_cTheta2", Fr(52186, 100000), Fr(5218659386, 10 ** 10))
# Enc kapsamalari: SharpBounds.lean'deki enc_<ad> teoremlerinin AYNI sinirlari (gen_all.py bounds.json, "def.<ad>").
# Surum 1.1 degerleri (adim 2c/2d; regresyon kontrolu icin sabit):
REF11 = {
    "lam": (Fr(667, 1250), Fr(667, 1250)),
    "kap": (Fr(937, 2000), Fr(937, 2000)),
    "kapm": (Fr(7320310557018813, 15625000000000000), Fr(468499875649204033, 10 ** 18)),
    "iNs": (Fr(6250000000, 50261037345044919), Fr(100000000000, 804176597520718703)),
    "log2": (Fr(574417999917129, 828710000000000), Fr(574418000082871, 828710000000000)),
    "aJ": (Fr(4474543488109877377, 675000000000000000), Fr(15274543488649927381, 675000000000000000)),
    "invs2pi": (Fr(100000000000000000, 250662827463100051), Fr(2000000000000000, 5013256549262001)),
    "n1": (Fr(318309886183790671, 10 ** 18), Fr(19894367886486917, 62500000000000000)),
    "sqpi": (Fr(88622692545275801, 50000000000000000), Fr(177245385090551603, 10 ** 17)),
    "s2p": (Fr(159576912160573071, 200000000000000000), Fr(797884560802865357, 10 ** 18)),
    "lep": (Fr(121042244062891127, 10 ** 17), Fr(60521122055918637, 50000000000000000)),
}
ATOM_NAMES = list(REF11)


def set_atoms(enc):
    """Modul duzeyindeki atomlari (lam, kap, kapm, ...) verilen kapsamalarla kurar; BASE'i yeniden olusturur."""
    g = globals()
    for nm in ATOM_NAMES:
        lo, hi = enc[nm]
        g[nm] = A_(nm, S + "enc_" + nm, lo, hi)
    g["BASE"] = make_base()


N0D1 = Fr(372453, 500000)
N0Z = Fr(3091053, 500000)
n0D1_fin = IAtom("I.n0D1", "Ifin.n0D1", "enc_n0D1_fin", N0D1, N0D1)
n0z_fin = IAtom("I.n0z", "Ifin.n0z", "enc_n0z_fin", N0Z, N0Z)
n0v_fin = IAtom("(n0v I)", "(n0v Ifin)", "enc_n0v_fin", N0Z, N0Z)


def f42():
    return 4 + 2 / E


def z1n(n):
    return (sqpi * n) + ((2 * s2p) * (((n1 * lep) + n1) + (n / E)))


def a1n(n):
    return (sqpi * n) + (s2p * (((n1 * lep) + n1) + (n / E)))


# derived I-atoms (their Enc theorems are generated first)
DERIVED = [
    ("cZ", "(cZ I)", "(cZ Ifin)", lambda: (sqpi * n0D1_fin) + ((2 * s2p) * n1)),
    ("cA", "(cA I)", "(cA Ifin)", lambda: (sqpi * n0D1_fin) + (s2p * n1)),
    ("zv", "(zv I)", "(zv Ifin)", lambda: z1n(n0v_fin)),
    ("a1v", "(a1n (n0v I))", "(a1n (n0v Ifin))", lambda: a1n(n0v_fin)),
]

# ------------------------------------------------------------------ bicimler
# base: name -> (lean call with L, s tree, num tree)
H = Fr(1, 2)


def make_base():
    return [
        ("B1", "L", wrap(1), wrap(0)),
        ("B2", "flB2 L", wrap(1), log(lam / 2)),
        ("B3", "fll L", wrap(1), log(lam)),
        ("B4", "fLk L", wrap(H), log(kap)),
        ("B5", "flm L", wrap(1), 1 + log(lam)),
        ("B6", "fln L", wrap(1), 1 + log(((2 * kap) * kap) / PI)),
        ("B7", "fAsh L", wrap(H), log((((2 * PI) * lam) / kapm) + iNs)),
        ("B8", "fEsh L", wrap(H), log(((PI * lam) / kapm) + ((E + 1) * iNs))),
        ("B9", "fPsh L", wrap(H), log(((PI * lam) / kapm) + iNs)),
        ("B10", "fLsh L", wrap(H), log(((E + 1) * kap) + ((PI * lam) / kapm))),
        ("B11", "fPa L", wrap(H), log((((2 * PI) * lam) / kap) + iNs)),
    ]


set_atoms(REF11)
UNF_BASE = {"B1": [], "B2": ["flB2"], "B3": ["fll"], "B4": ["fLk"], "B5": ["flm", "fll"], "B6": ["fln"],
            "B7": ["fAsh"], "B8": ["fEsh"], "B9": ["fPsh"], "B10": ["fLsh"], "B11": ["fPa"]}


def merged_specs(at):
    """(name, needsI, parts [(gamma_tree, form)], const_tree) -- C_4d.py build_Q fm.merge, same order."""
    cZ, cA, zv, a1v = at["cZ"], at["cA"], at["zv"], at["a1v"]
    return [
        ("M1", False, [(1 / log2, "B4")], wrap(1)),
        ("M2", False, [(wrap(1), "B4")], aJ),
        ("M3", False, [(wrap(1), "B11")], f42()),
        ("M4", False, [(1 / E, "B11")], 2 / E),
        ("M5", True, [(cZ, "B4"), (invs2pi * f42(), "M2"), (wrap(1), "B3"), (cT, "B4")],
         f1 + zv + (2 / E) * invs2pi + PI / 2),
        ("M8", False, [(wrap(1), "B4")], wrap(1)),
        ("M9", True, [(n1, "B8")], n1 + n0z_fin / E),
        ("M11", False, [(aJ + 1 / E, "B9")], aJ * f42() + 2 / E),
        ("M12", False, [(wrap(1), "B3"), (cT, "B4")], wrap(0)),
        ("M13", True, [(cA, "B4")], a1v),
        ("M14", True, [(n1, "B10")], n1 + n0v_fin / E),
        ("M15", True, [(cZ, "B4"), (invs2pi * f42(), "M2"), (wrap(1), "B3"), (2 * cT, "B4")],
         f1 + zv + (2 / E) * invs2pi + PI / 2),
        ("M16", False, [(wrap(1), "B9")], f42()),
        ("M17", False, [(1 / E, "B9")], 2 / E),
        ("M18", False, [(wrap(1), "B5")], wrap(3)),
        ("M19", False, [(wrap(24), "B6")], wrap(24)),
    ]


MERGED_CALL = {"M1": "fM1 L", "M2": "fM2 L", "M3": "fM3 L", "M4": "fM4 L", "M5": "fM5 I L", "M6": "fM6 I L",
               "M7": "fM7 I L", "M8": "fM8 L", "M9": "fM9 I L", "M10": "fM10 I L", "M11": "fM11 L", "M12": "fM12 L",
               "M13": "fM13 I L", "M14": "fM14 I L", "M15": "fM15 I L", "M16": "fM16 L", "M17": "fM17 L",
               "M18": "fM18 L", "M19": "fM19 L"}
# elle; c_lo (zayiflatilmis, bkz. rapor). M6, M7 yalniz lambda'ya bagli; M10 = 2 log kappa'nin alt sinirina (surum).
MANUAL_BY_VERSION = {"1.1": {"M6": Fr(-6, 5), "M7": Fr(-6, 5), "M10": Fr(-153, 100)},
                     "1.3": {"M6": Fr(-6, 5), "M7": Fr(-6, 5), "M10": Fr(-195, 100)}}
MANUAL = dict(MANUAL_BY_VERSION["1.1"])
NEEDS_I = {"M5", "M6", "M7", "M9", "M10", "M13", "M14", "M15"}


def lean_name(f):
    return f  # B1..M19


def call(f, I="I"):
    c = dict((b[0], b[1]) for b in BASE).get(f) or MERGED_CALL[f]
    return c.replace(" I ", f" {I} ")


def floor2(x):
    import math
    return Fr(math.floor(x * 100), 100)


# ------------------------------------------------------------------ Lean: EstarForms.lean
def gen_forms(ref_clo):
    out = []
    w = out.append
    w("import Goldbach.Cert.EstarDefs")
    w("")
    w("/-!")
    w("# Affine forms `B₁ … B₁₁`, `M₁ … M₁₉` of §12.3: slopes, shifts, lower bounds (Phase 5, step 2c)")
    w("")
    w("**Generated file** — produced by `code/numerics/lean_certs/gen_estar_2c.py` (do not edit by hand).")
    w("")
    w("For every form `Φ` (base forms of `EstarDefs.lean`, merged forms `fM…` built as in `C_4d.py`")
    w("`build_Q`): `Φ(L) = s·L + num` (`…_eq`, by `ring`), `c := num/s`, `Φ(L) = s·(L + c)` (`…_norm`), and,")
    w("with the final inputs `Ifin`, `s > 0` and `c ≥ c^lo` (`…_spos`, `…_clo`; `Enc` certificates).")
    w("`c^lo` is the value used by the step-2b certificate `BoxEstar.lean` (`code/numerics/cert_box_2b.py`),")
    w("except for `M₆, M₇, M₁₀`, whose `c` depends on `𝗓₀, 𝖽₀, ℛ₁` (only bounded above in Lean); there a")
    w("weaker `c^lo` is proved and used.")
    w("-/")
    w("")
    w("namespace Goldbach.Cert.Estar")
    w("")
    w("open Goldbach.Cert Goldbach.Cert.Sharp Real")
    w("")
    w("theorem affine_norm {Φ s num L : ℝ} (hs : s ≠ 0) (h : Φ = s * L + num) : Φ = s * (L + num / s) := by")
    w("  rw [h, mul_add, mul_div_cancel₀ _ hs]")
    w("")
    w("/-! ## `c_Θ` with a two-sided enclosure -/")
    w("")
    w("theorem exp_neg_one_ge : (10 ^ 10 / 27182818286 : ℝ) ≤ Real.exp (-1) := by")
    w("  rw [Real.exp_neg, ← one_div]")
    w("  have h := enc_e.2")
    w("  calc (10 ^ 10 / 27182818286 : ℝ) = 1 / (27182818286 / 10 ^ 10) := by norm_num")
    w("    _ ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) h")
    w("")
    w("theorem cTheta_ge : (∑ j ∈ Finset.range 4, (10 ^ 10 / 27182818286 : ℝ) ^ (2 ^ j)) ≤ cTheta := by")
    w("  unfold cTheta")
    w("  refine le_trans ?_ (cTheta_summable.sum_le_tsum (Finset.range 4) (fun j _ => (Real.exp_pos _).le))")
    w("  apply Finset.sum_le_sum")
    w("  intro j _")
    w("  rw [cTheta_term_eq]")
    w("  exact pow_le_pow_left₀ (by norm_num) exp_neg_one_ge _")
    w("")
    w("theorem enc_cTheta2 : Enc cTheta (52186 / 100000) (5218659386 / 10 ^ 10) := by")
    w("  refine ⟨le_trans ?_ cTheta_ge, cTheta_le⟩")
    w("  simp only [Finset.sum_range_succ, Finset.sum_range_zero]")
    w("  norm_num")
    w("")
    w("/-! ## Inputs `Ifin` -/")
    w("")
    w(f"theorem enc_n0D1_fin : Enc Ifin.n0D1 {R(N0D1)} {R(N0D1)} := by")
    w("  simp only [Ifin, inputsOf, Box.n0D1]; exact Enc.lit _")
    w(f"theorem enc_n0z_fin : Enc Ifin.n0z {R(N0Z)} {R(N0Z)} := by")
    w("  simp only [Ifin, inputsOf, Box.n0Zeta]; exact Enc.lit _")
    w(f"theorem enc_n0v_fin : Enc (n0v Ifin) {R(N0Z)} {R(N0Z)} := by")
    w("  simp only [n0v, Ifin, inputsOf, Box.n0D1, Box.n0Zeta]")
    w("  rw [max_eq_right (by norm_num)]; exact Enc.lit _")
    w("")
    w("theorem Ifin_bounds : Ifin.Bounds := by")
    w("  have hc := enc_cL11")
    w("  have hc0 : 0 ≤ cL11 := le_trans (by norm_num) hc.1")
    w("  apply inputsOf_bounds")
    w("  · unfold Box.n0D1; exact ⟨by norm_num, by norm_num⟩")
    w("  · unfold Box.n0Zeta; exact ⟨by norm_num, by norm_num⟩")
    w("  · exact enc_a0Val")
    w("  · exact ⟨z0_nonneg, Box.z0_le.trans (by norm_num)⟩")
    w("  · exact ⟨J10_nonneg hc0, (Box.J10_le hc0).trans (by linarith [hc.2])⟩")
    w("")
    IFIN["on"] = True
    at = {}
    for nm, gen, fin, build in DERIVED:
        P = Prover()
        tree = build()
        lo, hi, t = P.enc(tree)
        w(f"theorem enc_{nm}_fin : Enc {fin} {R(lo)} {R(hi)} := by")
        out.extend(P.lines)
        w(f"  exact {t}")
        w("")
        at[nm] = IAtom(gen, fin, f"enc_{nm}_fin", lo, hi)
    IFIN["on"] = False
    # s/num trees for all forms
    forms = {}
    for nm, callL, s, num in BASE:
        forms[nm] = {"s": s, "num": num, "I": False, "unf": UNF_BASE[nm]}
    for nm, needI, parts, const in merged_specs(at):
        s = None
        num = None
        for g, f in parts:
            ts = g * forms[f]["s"]
            tn = g * forms[f]["num"]
            s = ts if s is None else s + ts
            num = tn if num is None else num + tn
        num = num + const
        unf = [f"f{nm}"] + sum((forms[f]["unf"] for _, f in parts), [])
        if any(f.startswith("M") for _, f in parts):
            unf += [f"f{f}" for _, f in parts if f.startswith("M")]
        forms[nm] = {"s": s, "num": num, "I": needI, "unf": unf}
    res = {}
    order = [b[0] for b in BASE] + [f"M{i}" for i in range(1, 20)]
    for nm in order:
        if nm in MANUAL:
            continue
        fd = forms[nm]
        Ip = " (I : Inputs)" if fd["I"] else ""
        Ia = " I" if fd["I"] else ""
        IF = " Ifin" if fd["I"] else ""
        w(f"/-! ### Form `{nm}` -/")
        w(f"noncomputable def s{nm}{Ip} : ℝ := {fd['s'].lean()}")
        w(f"noncomputable def num{nm}{Ip} : ℝ := {fd['num'].lean()}")
        w(f"noncomputable def c{nm}{Ip} : ℝ := num{nm}{Ia} / s{nm}{Ia}")
        Ib = "(I : Inputs) " if fd["I"] else ""
        cl = call(nm)
        unf = ", ".join(dict.fromkeys(fd["unf"] + ["f42"]))
        w(f"theorem {nm}_eq {Ib}(L : ℝ) : {cl} = s{nm}{Ia} * L + num{nm}{Ia} := by")
        if nm == "B1":
            w(f"  simp only [s{nm}, num{nm}]; ring")
        else:
            w(f"  simp only [{unf}, s{nm}, num{nm}]; ring")
        IFIN["on"] = True
        P = Prover()
        slo, shi, st = P.enc(fd["s"])
        assert slo > 0, nm
        w(f"theorem {nm}_spos : 0 < s{nm}{IF} := by")
        out.extend(P.lines)
        w(f"  exact Enc.pos {st} (by norm_num)")
        P = Prover()
        node = fd["num"] / fd["s"]
        clo_, chi_, ct = P.enc(node)
        IFIN["on"] = False
        target = ref_clo.get(nm)
        if target is None or target > clo_:
            target = floor2(clo_) - Fr(1, 100)
            res[nm] = {"c_lo": target, "source": "own (floor2 - 0.01)", "c_enc_lo": clo_}
        else:
            res[nm] = {"c_lo": target, "source": "BoxEstar (step 2b)", "c_enc_lo": clo_}
        w(f"theorem {nm}_clo : ({R(target)}) ≤ c{nm}{IF} := by")
        out.extend(P.lines)
        w(f"  exact le_trans (by norm_num) {ct}.1")
        w(f"theorem {nm}_norm {Ib}(L : ℝ) (hs : s{nm}{Ia} ≠ 0) : {cl} = s{nm}{Ia} * (L + c{nm}{Ia}) :=")
        w(f"  affine_norm hs ({nm}_eq{Ia} L)")
        w("")
    # manual forms M6, M7, M10
    IFIN["on"] = True
    P = Prover()
    aux = log(lam / 2) + 1 / (3 * E)
    alo, ahi, at6 = P.enc(aux)
    assert alo >= MANUAL["M6"]
    aux_lines = P.lines
    P2 = Prover()
    lk_lo, lk_hi, lkt = P2.enc(log(kap))
    assert lk_lo >= MANUAL["M10"] / 2
    IFIN["on"] = False
    w("/-! ### Forms `M₆`, `M₇`, `M₁₀` (coefficients `𝗓₀`, `𝖽₀`, `ℛ₁`; by hand) -/")
    w("noncomputable def sM6 (I : Inputs) : ℝ := 3 * I.z0")
    w("noncomputable def numM6 (I : Inputs) : ℝ := 3 * I.z0 * Real.log (lam / 2) + (I.z0 / Real.exp 1 + 4 / Real.exp 1)")
    w("noncomputable def cM6 (I : Inputs) : ℝ := numM6 I / sM6 I")
    w("noncomputable def sM7 (I : Inputs) : ℝ := 3 * d0 I")
    w("noncomputable def numM7 (I : Inputs) : ℝ :=")
    w("  3 * d0 I * Real.log (lam / 2) + (d0 I / Real.exp 1 + 2 * Real.sqrt 2 * I.z0 / Real.exp 1 + 2 + c_e)")
    w("noncomputable def cM7 (I : Inputs) : ℝ := numM7 I / sM7 I")
    w("noncomputable def sM10 : ℝ := cTheta * (1 / 2)")
    w("noncomputable def numM10 (I : Inputs) : ℝ := cTheta * Real.log kap + R1 I")
    w("noncomputable def cM10 (I : Inputs) : ℝ := numM10 I / sM10")
    w("theorem M6_eq (I : Inputs) (L : ℝ) : fM6 I L = sM6 I * L + numM6 I := by")
    w("  simp only [fM6, flB2, sM6, numM6]; ring")
    w("theorem M7_eq (I : Inputs) (L : ℝ) : fM7 I L = sM7 I * L + numM7 I := by")
    w("  simp only [fM7, flB2, sM7, numM7]; ring")
    w("theorem M10_eq (I : Inputs) (L : ℝ) : fM10 I L = sM10 * L + numM10 I := by")
    w("  simp only [fM10, fLk, sM10, numM10]; ring")
    w("theorem M6_norm (I : Inputs) (L : ℝ) (hs : sM6 I ≠ 0) : fM6 I L = sM6 I * (L + cM6 I) :=")
    w("  affine_norm hs (M6_eq I L)")
    w("theorem M7_norm (I : Inputs) (L : ℝ) (hs : sM7 I ≠ 0) : fM7 I L = sM7 I * (L + cM7 I) :=")
    w("  affine_norm hs (M7_eq I L)")
    w("theorem M10_norm (I : Inputs) (L : ℝ) (hs : sM10 ≠ 0) : fM10 I L = sM10 * (L + cM10 I) :=")
    w("  affine_norm hs (M10_eq I L)")
    w(f"theorem enc_auxM6 : Enc (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) {R(alo)} {R(ahi)} := by")
    out.extend(aux_lines)
    w(f"  exact {at6}")
    w(f"theorem enc_logkap : Enc (Real.log kap) {R(lk_lo)} {R(lk_hi)} := by")
    out.extend(P2.lines)
    w(f"  exact {lkt}")
    w("theorem z0_fin_pos : 0 < Ifin.z0 := Box.z0_pos")
    w("theorem d0_fin_pos : 0 < d0 Ifin := lt_of_lt_of_le one_pos (enc_d0 Ifin Ifin_bounds).1")
    w("theorem M6_spos : 0 < sM6 Ifin := by unfold sM6; linarith [z0_fin_pos]")
    w("theorem M7_spos : 0 < sM7 Ifin := by unfold sM7; linarith [d0_fin_pos]")
    w("theorem M10_spos : 0 < sM10 := by unfold sM10; linarith [enc_cTheta2.1]")
    w(f"theorem M6_clo : ({R(MANUAL['M6'])}) ≤ cM6 Ifin := by")
    w("  have hz := z0_fin_pos")
    w("  have ha := enc_auxM6.1")
    w("  have he := Real.exp_pos 1")
    w("  unfold cM6 numM6 sM6")
    w("  rw [le_div_iff₀ (by positivity)]")
    w("  have h1 : 3 * Ifin.z0 * (1 / (3 * Real.exp 1)) = Ifin.z0 / Real.exp 1 := by field_simp")
    w("  have h2 : 0 ≤ 4 / Real.exp 1 := by positivity")
    w(f"  have h3 : 3 * Ifin.z0 * ({R(MANUAL['M6'])}) ≤ 3 * Ifin.z0 * (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) :=")
    w("    mul_le_mul_of_nonneg_left (le_trans (by norm_num) ha) (by positivity)")
    w("  nlinarith")
    w(f"theorem M7_clo : ({R(MANUAL['M7'])}) ≤ cM7 Ifin := by")
    w("  have hd := d0_fin_pos")
    w("  have hz := (Ifin_bounds).z0.1")
    w("  have hce := ce_nonneg")
    w("  have ha := enc_auxM6.1")
    w("  have he := Real.exp_pos 1")
    w("  unfold cM7 numM7 sM7")
    w("  rw [le_div_iff₀ (by positivity)]")
    w("  have h1 : 3 * d0 Ifin * (1 / (3 * Real.exp 1)) = d0 Ifin / Real.exp 1 := by field_simp")
    w("  have h2 : 0 ≤ 2 * Real.sqrt 2 * Ifin.z0 / Real.exp 1 := by positivity")
    w(f"  have h3 : 3 * d0 Ifin * ({R(MANUAL['M7'])}) ≤ 3 * d0 Ifin * (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) :=")
    w("    mul_le_mul_of_nonneg_left (le_trans (by norm_num) ha) (by positivity)")
    w("  nlinarith")
    w(f"theorem M10_clo : ({R(MANUAL['M10'])}) ≤ cM10 Ifin := by")
    w("  have hc := enc_cTheta2.1")
    w("  have hR := (enc_R1 Ifin Ifin_bounds).1")
    w("  have hk := enc_logkap.1")
    w("  unfold cM10 numM10 sM10")
    w("  rw [le_div_iff₀ (by norm_num; linarith)]")
    w(f"  have h3 : cTheta * ({R(MANUAL['M10'] / 2)}) ≤ cTheta * Real.log kap :=")
    w("    mul_le_mul_of_nonneg_left (le_trans (by norm_num) hk) (by linarith)")
    w("  nlinarith")
    w("")
    w("end Goldbach.Cert.Estar")
    for nm in MANUAL:
        res[nm] = {"c_lo": MANUAL[nm], "source": "by hand (weaker than step 2b)", "c_enc_lo": None}
    return "\n".join(out) + "\n", res


# ------------------------------------------------------------------ sembolik polinom (build_Q aynasi)
class C:
    """Coefficient: Lean string (sum of products)."""

    def __init__(self, s):
        self.s = s


class Poly:
    def __init__(self, t=None):
        self.t = t or {}  # (ypow:int, forms tuple) -> list of coefficient strings (product terms)

    @staticmethod
    def const(s):
        return Poly({(0, ()): [s]})

    @staticmethod
    def Np(e):  # N^e = y^(-4e)
        k = -4 * Fr(e)
        assert k.denominator == 1
        return Poly({(int(k), ()): ["1"]})

    @staticmethod
    def F(name, b=1):
        return Poly({(0, ((name, Fr(b)),)): ["1"]})

    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        t = {k: list(v) for k, v in self.t.items()}
        for k, v in o.t.items():
            t.setdefault(k, []).extend(v)
        return Poly(t)

    __radd__ = __add__

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        t = {}
        for (e1, f1), v1 in self.t.items():
            for (e2, f2), v2 in o.t.items():
                d = dict(f1)
                for fn, b in f2:
                    d[fn] = d.get(fn, Fr(0)) + b
                key = (e1 + e2, tuple(sorted((k, b) for k, b in d.items() if b != 0)))
                prods = [mulstr(a, b) for a in v1 for b in v2]
                t.setdefault(key, []).extend(prods)
        return Poly(t)

    __rmul__ = __mul__

    def sq(self):
        return self * self


def mulstr(a, b):
    if a == "1":
        return b
    if b == "1":
        return a
    return f"{a} * {b}"


def build_Q_sym():
    """Mirror of C_4d.py build_Q with Lean coefficient strings; 'S7' = sqrt(B7) (Python: B7^(1/2))."""
    Fp = Poly.F
    Np = Poly.Np
    INV = "invs2pi"
    LkLl = Fp("B4") * Fp("B3") * "(1 / log2)"
    br = Fp("M5") + LkLl
    JA_Pa = (Fp("M2") * Fp("M3") + Fp("B11", 2) * "(1 / 2 : ℝ)" + Fp("M4")) * INV
    sig = Np(Fr(1, 4)) * br * "Real.sqrt kap" \
        + Np(Fr(-1, 4)) * JA_Pa * "Real.sqrt ((kap / lam) + (((2 : ℝ) * Real.pi) / kap))" \
        + LkLl + Fp("B4") * "cTheta" + Np(Fr(1, 2)) * Fp("M1") * "(kap / Real.pi)"
    Qs = Poly.const("I.a1") + Fp("B1", -1) * "I.a0" + sig * Np(Fr(-3, 4)) * Fp("B1", -1)
    eA1 = Np(Fr(1, 2)) * Fp("M6") * "Real.sqrt (lam / 2)" + Fp("M7") \
        + Np(Fr(-1, 2)) * "(2 * d0 I / Real.exp 1 * Real.sqrt (2 / lam))"
    XZ = Np(Fr(1, 2)) * Fp("M8") * "(3 * a1z I * c8bP 10000 / Real.pi * Real.sqrt lam)" \
        + Np(Fr(3, 4)) * Fp("M9") * "(2 * chalfP 10000 * lam / Real.sqrt kapm)"
    JaP = (Fp("M11") + Fp("B9", 2) * "(1 / 2 : ℝ)") * INV
    Xh = Fp("B7") * Fp("M8") * (LkLl + Fp("M10") + Np(Fr(-1, 4)) * JaP * "Real.sqrt w") * "(c8bP 10000 / Real.pi)"
    XT = Fp("B7") * Np(Fr(1, 2)) * Fp("M12") * "(c8bP 10000 / Real.pi * kap)"
    eI = eA1 + Np(Fr(1, 2)) * "(lam / (8 * kapm))" + (XZ + Xh + XT) * "2"
    Qi = Poly.const("(lam / 4)") + Fp("B1", -1) * "max 0 i0" + eI * Np(-1) * Fp("B1", -1)
    inner = Fp("M13") + Fp("M14") * Fp("S7") * "sqpi"
    QJZ = Fp("M8") * inner.sq() * Np(Fr(-1, 2)) * Fp("B1", -3) * "(2 * lam ^ 2 / Real.pi * c8bP 10000)"
    JA_P = (Fp("M2") * Fp("M16") + Fp("B9", 2) * "(1 / 2 : ℝ)" + Fp("M17")) * INV
    hQ = Fp("M15") + LkLl * "2" + Np(Fr(-1, 4)) * JA_P * "Real.sqrt w"
    QJH = Fp("M8") * hQ.sq() * Np(Fr(-3, 2)) * Fp("B1", -3) * "(lam / 2 * c8bP 10000)"
    QB1 = (Fp("B5", 3) * "Real.exp (-2)" + Fp("B5", 2) * Fp("M18") * "(15 / 8 : ℝ)") \
        * Np(Fr(-1, 2)) * Fp("B1", -3) * "(4 * cTg * lam ^ 3 / kapm ^ 2)"
    QB2 = (Fp("B6", 3) * "14" + Fp("B6", 2) * "12" + Fp("M19")) * Np(Fr(-1, 2)) * Fp("B1", -3) \
        * "(2 * cTg * kap ^ 4 / Real.pi ^ 5)"
    return {"s": Qs, "i": Qi, "JZn": QJZ, "JHn": QJH, "B1n": QB1, "B2n": QB2}


def key_struct(key):
    """(a, [(form, b)]) with S7^k -> B7^(k/2), as in Python's Poly."""
    yp, fs = key
    d = {}
    for f, b in fs:
        if f == "S7":
            d["B7"] = d.get("B7", Fr(0)) + b / 2
        else:
            d[f] = d.get(f, Fr(0)) + b
    return (Fr(yp, 4), tuple(sorted((f, b) for f, b in d.items() if b != 0)))


# ------------------------------------------------------------------ Lean: EstarMono.lean
def factor_lean(f, b):
    """Lean factor for form f with integer exponent b (g_k side, forms as functions of L)."""
    if f == "B1":
        assert b < 0
        return "L⁻¹" if b == -1 else f"L⁻¹ ^ {-b}"
    base = "Real.sqrt (fAsh L)" if f == "S7" else call(f)
    assert b > 0 and b.denominator == 1
    return f"({base})" if b == 1 else f"({base}) ^ {int(b)}"


QNAMES = {"s": "sN", "i": "iN", "JZn": "QJZ", "JHn": "QJH", "B1n": "QB1", "B2n": "QB2"}
HASI = {"s": True, "i": True, "JZn": True, "JHn": True, "B1n": False, "B2n": False}
EXPAND_UNFOLD = {
    "s": "sN, sigSN, sig_brN, sig_JN, sig_gapN, Rsh, Jsh, fTh",
    "i": "iN, eIN, eA1N, XZN, XhN, h1shN, XTN, Jsh, fTh",
    "JZn": "QJZ, JZN, ashN, lshN",
    "JHn": "QJH, JHN, hQN, Rsh, Jsh, fTh",
    "B1n": "QB1, B1N",
    "B2n": "QB2, B2N",
}
MERGED_UNFOLD = ", ".join([f"fM{i}" for i in range(1, 20)] + ["f42"])

HELPERS = r"""
theorem Nst_pos : (0 : ℝ) < Nst := by unfold Nst; norm_num

theorem L30 {N : ℝ} (hN : Nst ≤ N) : 30 ≤ Real.log N := by
  have h1 := Box.Lstar_lo_le
  unfold Box.LstarLo at h1
  have h2 : Real.log 64670000000000 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by unfold Nst at hN; exact hN)
  linarith

theorem one_lt_of_Nst {N : ℝ} (hN : Nst ≤ N) : 1 < N := by
  unfold Nst at hN; linarith

theorem exp30_le : Real.exp 30 ≤ Nst := by
  have h := L30 (le_refl Nst)
  calc Real.exp 30 ≤ Real.exp (Real.log Nst) := Real.exp_le_exp.mpr h
    _ = Nst := Real.exp_log Nst_pos

theorem Ici_sub : Ici Nst ⊆ Ici (Real.exp 30) := Set.Ici_subset_Ici.mpr exp30_le

theorem xq_eq_rpow {N : ℝ} (hN : 0 ≤ N) : xq N = N ^ (1 / 4 : ℝ) := by
  unfold xq
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN]
  norm_num

theorem Npow_quarter {N : ℝ} (hN : 0 < N) (p : ℕ) : N ^ (-((p : ℝ) / 4)) = (xq N)⁻¹ ^ p := by
  rw [xq_eq_rpow hN.le, show -((p : ℝ) / 4) = (1 / 4 : ℝ) * (-(p : ℝ)) by ring, Real.rpow_mul hN.le,
    Real.rpow_neg (Real.rpow_nonneg hN.le _), Real.rpow_natCast, inv_pow]

theorem rpow_negnat {u : ℝ} (hu : 0 < u) (n : ℕ) : u ^ (-((n : ℕ) : ℝ)) = (u ^ n)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.rpow_natCast]

theorem rpow_half {u : ℝ} (hu : 0 ≤ u) : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm

theorem cB1_zero : cB1 = 0 := by unfold cB1 numB1 sB1; norm_num

theorem Nfacts {N : ℝ} (hN : 1 < N) : 0 < N ∧ 0 < xq N ∧ 0 < Real.log N ∧ Real.sqrt N = xq N ^ 2 ∧
    N = xq N ^ 4 ∧ Real.sqrt (lam * N / 2) = Real.sqrt (lam / 2) * xq N ^ 2 ∧
    Real.sqrt (2 / (lam * N)) = Real.sqrt (2 / lam) * (xq N)⁻¹ ^ 2 ∧
    Real.sqrt (lam * N) = Real.sqrt lam * xq N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < xq N := by unfold xq; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN0)
  have h1 : Real.sqrt N = xq N ^ 2 := by unfold xq; rw [Real.sq_sqrt (Real.sqrt_nonneg N)]
  have hl : (0 : ℝ) ≤ lam := by unfold lam; norm_num
  refine ⟨hN0, hx, Real.log_pos hN, h1, ?_, ?_, ?_, ?_⟩
  · rw [show xq N ^ 4 = (xq N ^ 2) ^ 2 by ring, ← h1, Real.sq_sqrt hN0.le]
  · rw [show lam * N / 2 = lam / 2 * N by ring, Real.sqrt_mul (by positivity) N, h1]
  · rw [← div_div, Real.sqrt_div' _ hN0.le, h1]; ring
  · rw [Real.sqrt_mul hl N, h1]

theorem ne_facts : log2 ≠ 0 ∧ Real.exp 1 ≠ 0 ∧ Real.pi ≠ 0 ∧ kapm ≠ 0 ∧ Real.sqrt kapm ≠ 0 := by
  have hk := enc_kapm.pos (by norm_num)
  exact ⟨(enc_log2.pos (by norm_num)).ne', (Real.exp_pos 1).ne', Real.pi_ne_zero, hk.ne',
    (Real.sqrt_pos.mpr hk).ne'⟩

theorem hc_of {bcl : List (ℝ × ℝ × ℝ)} {N : ℝ} (hN : Nst ≤ N) (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1)
    (hpos : ∀ p ∈ bcl, 0 < 30 + p.2.2) :
    ∀ p ∈ bcl.map (fun p => (p.1, p.2.1)), 0 < Real.log N + p.2 := by
  intro q hq
  simp only [List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have := hlo p hp; have := hpos p hp; have := L30 hN
  simp only; linarith

/-- Positivity facts for the atoms of the coefficients (final inputs). -/
theorem atom_facts : 0 < lam ∧ 0 < kap ∧ 0 < invs2pi ∧ 0 < log2 ∧ 0 < cTheta ∧ 0 ≤ Ifin.a1 ∧ 0 ≤ Ifin.a0 ∧
    0 < d0 Ifin ∧ 0 ≤ a1z Ifin ∧ 0 ≤ c8bP 10000 ∧ 0 ≤ chalfP 10000 ∧ 0 < kapm ∧ 0 < sqpi ∧ 0 ≤ cTg := by
  have hb := Ifin_bounds
  refine ⟨enc_lam.pos (by norm_num), enc_kap.pos (by norm_num), enc_invs2pi.pos (by norm_num),
    enc_log2.pos (by norm_num), enc_cTheta2.pos (by norm_num), hb.a1.1, hb.a0.1, d0_fin_pos,
    le_trans (by norm_num) (enc_a1z Ifin hb).1, c8bP_nonneg, chalfP_nonneg, enc_kapm.pos (by norm_num),
    enc_sqpi.pos (by norm_num), enc_cTg.1⟩
"""


def gen_mono(Qs, ref_mons, clo, only=None):
    out = []
    w = out.append
    w("import Goldbach.Cert.EstarForms")
    w("import Goldbach.Cert.BoxEstar")
    w("")
    w("/-!")
    w("# (E*)(ii) in Lean: expansion of the six quantities into 46 monomials and their monotonicity")
    w("(Phase 5, step 2c)")
    w("")
    w("**Generated file** — produced by `code/numerics/lean_certs/gen_estar_2c.py` (do not edit by hand).")
    w("")
    w("`g…` are the monomials of the expansion rule (X1′)–(X6) of `lemmas_4c_part3.md` §12.1, written with")
    w("`y = N^{-1/4}`, `L = log N` and the affine forms of `EstarForms.lean`; the list is the symbolic mirror of")
    w("`C_4d.py` `build_Q`; its structure `(a, forms, exponents)` coincides with the 46 monomials of the")
    w("step-2b certificate `BoxEstar.lean` (checked by the generator; `g<k>` ↔ `monoData<k>`). Proved here:")
    w("* `…_expand`: each `𝒬(N)` (definitions of `EstarDefs.lean`, copies of `SharpDefs.lean`) **equals** the")
    w("  sum of its monomials (`field_simp; ring`) — the expansion of §12.1 is verified in Lean;")
    w("* `g…_mono`: each monomial equals `Box.mono γ a bc` with the actual shifts `c_j` and `γ ≥ 0`;")
    w("* `g…_anti`: each monomial is nonincreasing on `[N_*, ∞)` (`Box.A7_of_lower`, `L₀ = 30`, `c_j ≥ c_j^lo`);")
    w("* `anti_…`, `nonneg_…`: each `𝒬` is nonincreasing and nonnegative on `[N_*, ∞)`.")
    w("-/")
    w("")
    w("namespace Goldbach.Cert.Estar")
    w("")
    w("open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Cert.Box Real Set")
    w(HELPERS)
    ref_by_Q = {}
    for idx, m in enumerate(ref_mons):
        k = (Fr(m["a"]), tuple(sorted((t["form"], Fr(t["b"])) for t in m["terms"])))
        ref_by_Q.setdefault(m["Q"], {})[k] = idx
    report = {"monomials": [], "a7": []}
    for qn in ["s", "i", "JZn", "JHn", "B1n", "B2n"]:
        if only and qn not in only:
            continue
        P = Qs[qn]
        keys = list(P.t.keys())
        mine = {key_struct(k): k for k in keys}
        assert len(mine) == len(keys), qn
        ref = ref_by_Q[qn]
        assert set(mine.keys()) == set(ref.keys()), (qn, set(mine) ^ set(ref))
        items = sorted(mine.items(), key=lambda kv: ref[kv[0]])
        hasI = HASI[qn]
        Ip = "(I : Inputs) " if hasI else ""
        Ia = " I" if hasI else ""
        Ifn = " Ifin" if hasI else ""
        gnames = []
        w(f"/-! ## `{qn}` -/")
        for ks, key in items:
            ridx = ref[ks]
            yp, fs = key
            assert yp >= 0
            terms = P.t[key]
            coef = " + ".join(f"({c})" for c in terms) if len(terms) > 1 else terms[0]
            if coef == "1":
                coef = "(1 : ℝ)"
            if not hasI:
                assert " I" not in coef and "I." not in coef
            facs = [f"gco{ridx}{Ia}"]
            if yp > 0:
                facs.append("y" if yp == 1 else f"y ^ {yp}")
            for f, b in fs:
                facs.append(factor_lean(f, b))
            g = f"g{ridx}"
            gnames.append(g)
            w(f"/-- Coefficient of monomial {ridx} of `{qn}`. -/")
            w(f"noncomputable def gco{ridx} {Ip}: ℝ := {coef}")
            w(f"/-- Monomial {ridx} of `{qn}` (`BoxEstar.monoData{ridx}`). -/")
            w(f"noncomputable def {g} {Ip}(y L : ℝ) : ℝ := {' * '.join(facs)}")
            report["monomials"].append({"Q": qn, "index": ridx, "a": str(ks[0]),
                                        "forms": [[f, str(b)] for f, b in ks[1]], "n_coef_terms": len(terms)})
        Qn = QNAMES[qn]
        gsum = " + ".join(f"{g}{Ia} (xq N)⁻¹ (Real.log N)" for g in gnames)
        w("")
        w(f"/-- **Expansion** of `{qn}` into its {len(gnames)} monomials (verified, not assumed). -/")
        w(f"theorem {Qn}_expand {Ip}{{N : ℝ}} (hN : 1 < N) :")
        w(f"    {Qn}{Ia} N = {gsum} := by")
        w("  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN")
        w(f"  simp only [{EXPAND_UNFOLD[qn]}, {', '.join(gnames)}, {', '.join('gco' + g[1:] for g in gnames)}]")
        w(f"  simp only [{MERGED_UNFOLD}]")
        w("  simp only [h1, h5, h6, h7]")
        w("  generalize xq N = x at hx h4 ⊢")
        w("  generalize Real.log N = L at hL ⊢")
        w("  subst h4")
        w("  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts")
        w("  have hn6 := hx.ne'")
        w("  have hn7 := hL.ne'")
        w("  field_simp")
        w("  try ring")
        w("")
        for (ks, key), g in zip(items, gnames):
            write_mono(w, g, ref[ks], key, ks, clo, Ifn, report)
        w(f"theorem anti_{Qn} : AntitoneOn ({Qn}{Ifn}) (Ici Nst) := by")
        w("  have hsum : AntitoneOn (fun N => " +
          " + ".join(f"{g}{Ifn} (xq N)⁻¹ (Real.log N)" for g in gnames) + ") (Ici Nst) := by")
        acc = f"{gnames[0]}_anti"
        for g in gnames[1:]:
            acc = f"({acc}).add {g}_anti"
        w(f"    exact {acc}")
        w(f"  exact hsum.congr (fun N hN => ({Qn}_expand{Ifn} (one_lt_of_Nst hN)).symm)")
        w(f"theorem nonneg_{Qn} {{N : ℝ}} (hN : Nst ≤ N) : 0 ≤ {Qn}{Ifn} N := by")
        w(f"  rw [{Qn}_expand{Ifn} (one_lt_of_Nst hN)]")
        for j, g in enumerate(gnames):
            w(f"  have h{j} := {g}_nonneg hN")
        w("  linarith")
        w("")
    w("end Goldbach.Cert.Estar")
    return "\n".join(out) + "\n", report


def form_c(f):
    if f == "B1":
        return "cB1", "sB1"
    if f == "M10":
        return "cM10 Ifin", "sM10"
    if f in NEEDS_I:
        return f"c{f} Ifin", f"s{f} Ifin"
    return f"c{f}", f"s{f}"


def norm_lemma(f):
    if f == "M10":
        return "M10_norm Ifin (Real.log N) M10_spos.ne'"
    if f in NEEDS_I:
        return f"{f}_norm Ifin (Real.log N) {f}_spos.ne'"
    return f"{f}_norm (Real.log N) {f}_spos.ne'"


def b_lean(b):
    b = Fr(b)
    if b.denominator == 1:
        n = int(b)
        return f"(({n} : ℕ) : ℝ)" if n > 0 else f"(-(({-n} : ℕ) : ℝ))"
    assert b == Fr(1, 2)
    return "(1 / 2 : ℝ)"


def write_mono(w, g, r, key, ks, clo, Ifn, report):
    yp, fs = key
    a, fsb = ks
    ents = []
    for f, b in fsb:
        c, s = form_c(f)
        ents.append((f, b, c, s, clo[f]["c_lo"]))
    # exact A7 check (Python) with the c_lo used
    ssum = sum((Fr(b) / (L0 + lo) for f, b, c, s, lo in ents if b > 0), Fr(0))
    assert all(L0 + lo > 0 for f, b, c, s, lo in ents)
    assert ssum <= a, (r, ssum, a)
    report["a7"].append({"index": r, "a": str(a), "sum": str(ssum), "margin": float(a - ssum)})
    bcl = ", ".join(f"({b_lean(b)}, {c}, ({R(lo)} : ℝ))" for f, b, c, s, lo in ents)
    sfac = []
    for f, b in fs:
        if f == "B1":
            continue
        if f == "S7":
            sfac.append(f"Real.sqrt sB7 ^ {int(b)}" if int(b) != 2 else "sB7")
        else:
            c, s = form_c(f)
            sfac.append(f"({s}) ^ {int(b)}")
    gam = " * ".join([f"gco{r}{Ifn}"] + sfac)
    w(f"noncomputable def bcl{r} : List (ℝ × ℝ × ℝ) := [{bcl}]")
    w(f"noncomputable def gam{r} : ℝ := {gam}")
    # hlo, hpos, hA, hgam
    w(f"theorem bcl{r}_lo : ∀ p ∈ bcl{r}, p.2.2 ≤ p.2.1 := by")
    if ents:
        w("  intro p hp")
        w(f"  simp only [bcl{r}, List.mem_cons, List.not_mem_nil, or_false] at hp")
        clos = ", ".join(sorted(set(f"{f}_clo" for f, *_ in ents)))
        w(f"  rcases hp with {' | '.join(['rfl'] * len(ents))} <;> dsimp only <;> linarith [{clos}]")
    else:
        w(f"  intro p hp; simp [bcl{r}] at hp")
    w(f"theorem bcl{r}_pos : ∀ p ∈ bcl{r}, 0 < 30 + p.2.2 := by")
    if ents:
        w("  intro p hp")
        w(f"  simp only [bcl{r}, List.mem_cons, List.not_mem_nil, or_false] at hp")
        w(f"  rcases hp with {' | '.join(['rfl'] * len(ents))} <;> norm_num")
    else:
        w(f"  intro p hp; simp [bcl{r}] at hp")
    w(f"theorem bcl{r}_A7 : a7sum (bcl{r}.map fun p => (p.1, p.2.2)) 30 ≤ ((({yp} : ℕ) : ℝ) / 4) := by")
    w(f"  simp only [a7sum, bcl{r}, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]")
    w("  norm_num")
    spos = sorted(set(f"{f}_spos" for f, b in fs if f not in ("B1",) and f != "S7") |
                  ({"B7_spos"} if any(f == "S7" for f, b in fs) else set()))
    w(f"theorem gam{r}_nonneg : 0 ≤ gam{r} := by")
    w("  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts")
    for j, sp in enumerate(spos):
        w(f"  have s{j} := {sp}")
    w(f"  unfold gam{r} gco{r}")
    w("  positivity")
    # mono equality
    w(f"theorem {g}_mono {{N : ℝ}} (hN : Nst ≤ N) : {g}{Ifn} (xq N)⁻¹ (Real.log N) =")
    w(f"    mono gam{r} ((({yp} : ℕ) : ℝ) / 4) (bcl{r}.map fun p => (p.1, p.2.1)) N := by")
    w("  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN")
    w("  have hL := L30 hN")
    w(f"  simp only [mono, bcl{r}, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]" if ents else f"  simp only [mono, bcl{r}, List.map_nil, List.prod_nil, mul_one]")
    w(f"  rw [Npow_quarter hN0 {yp}]")
    rw = []
    for f, b, c, s, lo in ents:
        if f == "B1":
            rw.append(f"rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) {-int(b)}")
        elif Fr(b) == Fr(1, 2):
            rw.append(f"rpow_half (u := Real.log N + {c}) (by linarith [{f}_clo])")
    if rw:
        w(f"  rw [{', '.join(rw)}]")
    w("  try simp only [Real.rpow_natCast]")
    w(f"  unfold {g} gam{r}")
    has_s7 = [int(b) for f, b in fs if f == "S7"]
    if has_s7 and has_s7[0] == 2:
        w("  rw [Real.sq_sqrt (by rw [B7_norm (Real.log N) B7_spos.ne']; have := B7_spos; "
          "nlinarith [B7_clo])]")
    norms = [norm_lemma(f) for f, b in fs if f not in ("B1", "S7")]
    if has_s7:
        norms.append(norm_lemma("B7"))
        if has_s7[0] == 1:
            norms.append("Real.sqrt_mul B7_spos.le")
    if norms:
        w(f"  rw [{', '.join(norms)}]")
    if any(f == "B1" for f, b in fs):
        w("  rw [cB1_zero, add_zero]")
    w("  ring")
    w(f"theorem {g}_anti : AntitoneOn (fun N => {g}{Ifn} (xq N)⁻¹ (Real.log N)) (Ici Nst) := by")
    w(f"  have hA := A7_of_lower gam{r}_nonneg bcl{r} bcl{r}_lo bcl{r}_pos bcl{r}_A7")
    w(f"  exact (hA.mono Ici_sub).congr (fun N hN => ({g}_mono hN).symm)")
    w(f"theorem {g}_nonneg {{N : ℝ}} (hN : Nst ≤ N) : 0 ≤ {g}{Ifn} (xq N)⁻¹ (Real.log N) := by")
    w(f"  rw [{g}_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl{r}_lo bcl{r}_pos)]")
    w(f"  exact mul_nonneg gam{r}_nonneg (Real.exp_pos _).le")
    w("")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-dir", required=True)
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", default=None)
    ap.add_argument("--seed", default="0")
    ap.add_argument("--forms-only", action="store_true")
    ap.add_argument("--only", default=None)
    ap.add_argument("--params", default="1.3", help="parametre surumu (params.py)")
    ap.add_argument("--bounds", default=None,
                    help="gen_all.py bounds.json (SharpBounds kapsamalari); Surum 1.1 disinda zorunlu")
    args = ap.parse_args()
    import params
    pv = params.use(args.params)
    MANUAL.clear()
    MANUAL.update(MANUAL_BY_VERSION[pv["version"]])
    if args.bounds:
        bj = json.load(open(args.bounds, encoding="utf-8"))
        enc = {nm: (Fr(bj["def." + nm]["lo"]), Fr(bj["def." + nm]["hi"])) for nm in ATOM_NAMES}
        if pv["version"] == "1.1":
            assert enc == REF11, "bounds.json Surum 1.1 kapsamalariyla ayni degil"
        assert enc["kap"] == (pv["kap"], pv["kap"]), "bounds.json kappa'si parametre surumuyle uyusmuyor"
        set_atoms(enc)
    else:
        assert pv["version"] == "1.1", "--bounds gerekli"
    ref = json.load(open(args.ref, encoding="utf-8"))["N10"]
    ref_clo = {}
    for m in ref["monomials"]:
        for t in m["terms"]:
            ref_clo[t["form"]] = Fr(t["c_lo"])
    txt, clo = gen_forms(ref_clo)
    open(os.path.join(args.lean_dir, "EstarForms.lean"), "w", encoding="utf-8", newline="\n").write(txt)
    print("forms:", {k: (str(v["c_lo"]), v["source"]) for k, v in clo.items()})
    if args.forms_only:
        return
    Qs = build_Q_sym()
    only = args.only.split(",") if args.only else None
    txt2, rep = gen_mono(Qs, ref["monomials"], clo, only)
    open(os.path.join(args.lean_dir, "EstarMono.lean"), "w", encoding="utf-8", newline="\n").write(txt2)
    rep["forms"] = {k: {"c_lo": str(v["c_lo"]), "source": v["source"],
                        "c_enc_lo": (str(v["c_enc_lo"]) if v["c_enc_lo"] is not None else None),
                        "c_lo_step2b": (str(ref_clo[k]) if k in ref_clo else None)} for k, v in clo.items()}
    rep["n_monomials"] = len(rep["monomials"])
    rep["per_Q"] = {}
    for m in rep["monomials"]:
        rep["per_Q"][m["Q"]] = rep["per_Q"].get(m["Q"], 0) + 1
    rep["min_A7_margin"] = min(x["margin"] for x in rep["a7"]) if rep["a7"] else None
    rep["structure_matches_step2b"] = True  # asserted in gen_mono (set equality of (a, forms, b) per Q)
    print("monomials:", rep["n_monomials"], rep["per_Q"], "min A7 margin:", rep["min_A7_margin"])
    if args.out:
        json.dump(rep, open(os.path.join(args.out, "gen_estar_report.json"), "w", encoding="utf-8"), indent=1)


if __name__ == "__main__":
    main()
