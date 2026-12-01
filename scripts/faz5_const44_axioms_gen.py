"""Phase 5 "M2½" (constant renewal, Sürüm 1.3): write Goldbach/Cert/Const44Axioms.lean.

Usage: python -B code/scripts/faz5_const44_axioms_gen.py
One `#print axioms` per declaration: every theorem of Analytic/LemmaEK.lean and Cert/BoxLemmaU.lean (the two
new/regenerated modules with new mathematics), and a fixed list of the final certificates of the other
regenerated/edited modules (Compose, Close2cBasic, Close2c, Close2d, EstarForms/EstarMono packages,
TheoremA, Elementary/Chebyshev). Deterministic.
"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
G = os.path.join(ROOT, "code", "lean", "Goldbach")


def thms(path, ns):
    src = open(path, encoding="utf-8").read()
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return [ns + n for n in re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M)]


FIXED = [
    # Compose (generated): composition, Lemma U♮ value, conditions
    "Goldbach.Cert.Sharp.C_formula_bounds_le", "Goldbach.Cert.Sharp.C_le_C_A_of_step2b",
    "Goldbach.Cert.Sharp.C_le_C_A", "Goldbach.Cert.Sharp.enc_a0Val", "Goldbach.Cert.Sharp.inputsOf_bounds",
    "Goldbach.Cert.Sharp.cond_C1", "Goldbach.Cert.Sharp.cond_C2", "Goldbach.Cert.Sharp.cond_C3a",
    "Goldbach.Cert.Sharp.cond_C3b", "Goldbach.Cert.Sharp.cond_C4a", "Goldbach.Cert.Sharp.cond_C4b",
    "Goldbach.Cert.Sharp.cond_C7", "Goldbach.Cert.Sharp.cond_Estar_i", "Goldbach.Cert.Sharp.cond_i0_neg",
    # SharpBounds / LemmaUa1 (generated)
    "Goldbach.Cert.Sharp.enc_kap", "Goldbach.Cert.Sharp.enc_kapm", "Goldbach.Cert.Sharp.enc_cbar",
    "Goldbach.Cert.Sharp.enc_Kp", "Goldbach.Cert.Sharp.enc_s", "Goldbach.Cert.Sharp.enc_i",
    "Goldbach.Cert.Sharp.enc_j", "Goldbach.Cert.Sharp.enc_b", "Goldbach.Cert.Sharp.enc_eta",
    "Goldbach.Cert.Sharp.enc_F2", "Goldbach.Cert.Sharp.enc_Nterm", "Goldbach.Cert.Sharp.phi1_le",
    "Goldbach.Cert.Sharp.enc_a1Val",
    # Close2cBasic (edited)
    "Goldbach.Cert.Sharp.a0Val_eq_def", "Goldbach.Cert.Sharp.a0_le",
    # BoxEstar (generated)
    "Goldbach.Cert.Box.estar_all", "Goldbach.Cert.Box.A7_of_lower", "Goldbach.Cert.Box.Lstar_lo_le",
    # EstarForms / EstarMono (generated) and Close2c, Close2d
    "Goldbach.Cert.Estar.Ifin_bounds", "Goldbach.Cert.Estar.M10_clo", "Goldbach.Cert.Estar.enc_logkap",
    "Goldbach.Cert.Estar.anti_sN", "Goldbach.Cert.Estar.anti_iN", "Goldbach.Cert.Estar.anti_QJZ",
    "Goldbach.Cert.Estar.anti_QJH", "Goldbach.Cert.Estar.anti_QB1", "Goldbach.Cert.Estar.anti_QB2",
    "Goldbach.Cert.Estar.KN_le", "Goldbach.Cert.Estar.propKstar_numeric",
    "Goldbach.Cert.Estar.propKstar_numeric_full",
    "Goldbach.Cert.Box.kapU_eq", "Goldbach.Cert.Box.lamU_eq", "Goldbach.Cert.Box.NstarU_eq",
    "Goldbach.Cert.Box.kapmU_eq", "Goldbach.Cert.Box.cbarU_eq", "Goldbach.Cert.Box.sklU_eq",
    # TheoremA (edited)
    "Goldbach.theoremA_final_iff", "Goldbach.E_eq_zero_of_binaryGoldbachUpTo", "Goldbach.corollaryC_of_theoremA",
    "Goldbach.C_A6sharp_le_C_A", "Goldbach.C_A6sharp_coarse_le_C_A", "Goldbach.C_A_sub_A6sharp_coarse",
    "Goldbach.C_A_le_C_A_v11", "Goldbach.C_4d_le_C_A", "Goldbach.C_v10_le_C_A", "Goldbach.C_coarse_le_C_A",
    "Goldbach.C_A_sub_coarse", "Goldbach.C_formula_reported_le_C_A", "Goldbach.C_le_C_A_of_factor_bounds",
    # Elementary/Chebyshev (edited)
    "Goldbach.Elementary.propKstar_of_sharp", "Goldbach.Elementary.C_formula_eq",
    "Goldbach.Elementary.theoremA_of_propKstar", "Goldbach.Elementary.corollaryC_of_propKstar",
]


def main():
    ek = thms(os.path.join(G, "Analytic", "LemmaEK.lean"), "Goldbach.Analytic.LemmaEK.")
    bu = thms(os.path.join(G, "Cert", "BoxLemmaU.lean"), "Goldbach.Cert.Box.")
    names = ek + bu + [n for n in FIXED if n not in ek and n not in bu]
    assert len(names) == len(set(names))
    L = ["import Goldbach.Analytic.LemmaEK", "import Goldbach.Elementary.Chebyshev", "", "/-!",
         "# Axiom audit — constant renewal C = 22/5 (definitions.md Sürüm 1.3)", "",
         "**Generated file** — produced by `code/scripts/faz5_const44_axioms_gen.py` (do not edit by hand).", "",
         f"Every theorem of `Analytic/LemmaEK.lean` ({len(ek)}) and `Cert/BoxLemmaU.lean` ({len(bu)}), and the final",
         f"certificates of the other regenerated/edited modules ({len(names) - len(ek) - len(bu)}); each must depend",
         "only on `propext`, `Classical.choice`, `Quot.sound`.", "-/", ""]
    L += [f"#print axioms {n}" for n in names]
    out = os.path.join(G, "Cert", "Const44Axioms.lean")
    open(out, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
    print(len(names), len(ek), len(bu))


if __name__ == "__main__":
    main()
