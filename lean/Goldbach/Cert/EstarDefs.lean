import Goldbach.Cert.Close2cBasic

/-!
# The ♯-quantities as functions of `N` (Phase 5, step 2c)

`code/notes/lemmas_4c_part3.md` §9.1 defines `𝔰^♯, 𝔦^♯, J_Z^♯, J_H^♯, B₁^♯, B₂^♯, 𝔧^♯, 𝔟^♯` for every
real `N ≥ N_*`; `SharpDefs.lean` writes them at `N = N_*` only. This file copies every
`N`-dependent definition of `SharpDefs.lean` **verbatim**, with the substitutions
`Nst ↦ N`, `sqN ↦ √N`, `N14 ↦ N^{1/4} = √√N` (`xq N`), `N34 ↦ (xq N)^3`, `L ↦ log N`, and the forms
`ℓ_λ, L_κ, ℓ_m, ℓ_𝗇^♯, 𝒜^♯, ℰ^♯, 𝒫^♯, ℒ^♯, 𝒫_a, L + log(λ/2), Θ^♯` as functions of `L`; the
constants `κ₋, N_*^{-1/2}, w_*` keep their `N_*` values (as in §9.1). `KN_Nst` checks by `rfl` that the
copy at `N = N_*` is `Kp` (the `K⁺_*` of `SharpDefs.lean`).

It also fixes the merged affine forms `M₁ … M₁₉` of §12.3 exactly as in `C_4d.py` `build_Q` (the
expansion rule (X1′)–(X3) of §12.1), and the six quantities `𝒬` of (E*)(ii).
-/

namespace Goldbach.Cert.Estar

open Goldbach.Cert Goldbach.Cert.Sharp Real

/-- The final inputs of steps 2a/2b (those of `Goldbach.Cert.Sharp.C_le_C_A`). -/
noncomputable def Ifin : Inputs := inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11)

/-- `N^{1/4} = √√N`. -/
noncomputable def xq (N : ℝ) : ℝ := Real.sqrt (Real.sqrt N)

/-! ## Base forms `B₁ … B₁₁` (§12.3) as functions of `L` (`B₁ = L` itself) -/

/-- `B₂ = L + log(λ/2)` -/
noncomputable def flB2 (L : ℝ) : ℝ := (L + (Real.log (lam / (2 : ℝ))))
/-- `B₃ = ℓ_λ = L + log λ` -/
noncomputable def fll (L : ℝ) : ℝ := (L + (Real.log lam))
/-- `B₄ = L_κ = L/2 + log κ` -/
noncomputable def fLk (L : ℝ) : ℝ := ((L / (2 : ℝ)) + (Real.log kap))
/-- `B₅ = ℓ_m = 1 + ℓ_λ` -/
noncomputable def flm (L : ℝ) : ℝ := ((1 : ℝ) + fll L)
/-- `B₆ = ℓ_𝗇^♯ = 1 + L + log(2κ²/π)` -/
noncomputable def fln (L : ℝ) : ℝ := (((1 : ℝ) + L) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))
/-- `B₇ = 𝒜^♯` -/
noncomputable def fAsh (L : ℝ) : ℝ :=
  ((L / (2 : ℝ)) + (Real.log (((((2 : ℝ) * Real.pi) * lam) / kapm) + iNs)))
/-- `B₈ = ℰ^♯` -/
noncomputable def fEsh (L : ℝ) : ℝ :=
  ((L / (2 : ℝ)) + (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs))))
/-- `B₉ = 𝒫^♯` -/
noncomputable def fPsh (L : ℝ) : ℝ := ((L / (2 : ℝ)) + (Real.log (((Real.pi * lam) / kapm) + iNs)))
/-- `B₁₀ = ℒ^♯` -/
noncomputable def fLsh (L : ℝ) : ℝ :=
  ((L / (2 : ℝ)) + (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm))))
/-- `B₁₁ = 𝒫_a` -/
noncomputable def fPa (L : ℝ) : ℝ :=
  ((L / (2 : ℝ)) + (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs)))
/-- `Θ^♯ = L_κ ℓ_λ / log 2 + c_Θ L_κ` -/
noncomputable def fTh (L : ℝ) : ℝ := (((fLk L * fll L) / log2) + (cTheta * fLk L))

/-! ## The ♯-quantities as functions of `N` (copies of `SharpDefs.lean`) -/

/-- `sig_br` -/
noncomputable def sig_brN (I : Inputs) (N : ℝ) : ℝ :=
  (((Real.sqrt kap) * xq N) * ((((Rsh I (fLk (Real.log N))) + fll (Real.log N)) + (Real.pi / (2 : ℝ)))
    + fTh (Real.log N)))
/-- `sig_J` -/
noncomputable def sig_JN (N : ℝ) : ℝ :=
  (((Real.sqrt ((kap / lam) + (((2 : ℝ) * Real.pi) / kap))) / xq N) *
    (Jsh (fLk (Real.log N) + aJ) (fPa (Real.log N))))
/-- `sig_gap` -/
noncomputable def sig_gapN (N : ℝ) : ℝ :=
  (((kap / Real.pi) * Real.sqrt N) * ((1 : ℝ) + (fLk (Real.log N) / log2)))
/-- `σ_S^♯(N)` -/
noncomputable def sigSN (I : Inputs) (N : ℝ) : ℝ :=
  ((((sig_brN I N) + sig_JN N) + fTh (Real.log N)) + sig_gapN N)
/-- `𝔰^♯(N) = a₁ + a₀/L + σ_S^♯/(N^{3/4} L)` -/
noncomputable def sN (I : Inputs) (N : ℝ) : ℝ :=
  ((I.a1 + (I.a0 / Real.log N)) + ((sigSN I N) / ((xq N ^ 3) * Real.log N)))

/-- `ε_{A1}^♯(N)` -/
noncomputable def eA1N (I : Inputs) (N : ℝ) : ℝ :=
  (((((((Real.sqrt ((lam * N) / (2 : ℝ))) * (((4 : ℝ) / (Real.exp 1)) + (I.z0 * (((3 : ℝ) *
    flB2 (Real.log N)) + ((1 : ℝ) / (Real.exp 1)))))) + ((((2 : ℝ) * (Real.sqrt (2 : ℝ))) * I.z0) /
    (Real.exp 1))) + ((d0 I) * (((3 : ℝ) * flB2 (Real.log N)) + ((1 : ℝ) / (Real.exp 1))))) +
    ((((2 : ℝ) * (d0 I)) / (Real.exp 1)) * (Real.sqrt ((2 : ℝ) / (lam * N))))) + (2 : ℝ)) + c_e)
/-- `𝒳_Z^♯(N)` -/
noncomputable def XZN (I : Inputs) (N : ℝ) : ℝ :=
  (((((((3 : ℝ) * (a1z I)) * (c8bP 10000)) / Real.pi) * (Real.sqrt (lam * N))) *
    ((1 : ℝ) + fLk (Real.log N))) + ((((((2 : ℝ) * (chalfP 10000)) * lam) / (Real.sqrt kapm)) *
    (xq N ^ 3)) * (((n1 * fEsh (Real.log N)) + n1) + (I.n0z / (Real.exp 1)))))
/-- `𝔥₁^♯(N)` -/
noncomputable def h1shN (I : Inputs) (N : ℝ) : ℝ :=
  ((R1 I) + (((Real.sqrt w) / xq N) * (Jsh aJ (fPsh (Real.log N)))))
/-- `𝒳_h^♯(N)` -/
noncomputable def XhN (I : Inputs) (N : ℝ) : ℝ :=
  (((((c8bP 10000) / Real.pi) * fAsh (Real.log N)) * ((1 : ℝ) + fLk (Real.log N))) *
    (fTh (Real.log N) + (h1shN I N)))
/-- `𝒳_Θ^♯(N)` -/
noncomputable def XTN (N : ℝ) : ℝ :=
  ((((((c8bP 10000) / Real.pi) * fAsh (Real.log N)) * kap) * Real.sqrt N) *
    (fll (Real.log N) + (cTheta * fLk (Real.log N))))
/-- `ε_I^♯(N)` -/
noncomputable def eIN (I : Inputs) (N : ℝ) : ℝ :=
  (((((eA1N I N) + ((lam * Real.sqrt N) / ((8 : ℝ) * kapm))) + ((2 : ℝ) * (XZN I N))) +
    ((2 : ℝ) * (XhN I N))) + ((2 : ℝ) * XTN N))
/-- `𝔦^♯(N) = λ/4 + i₀⁺/L + ε_I^♯/(N L)` -/
noncomputable def iN (I : Inputs) (N : ℝ) : ℝ :=
  (((lam / (4 : ℝ)) + ((max 0 i0) / Real.log N)) + ((eIN I N) / (N * Real.log N)))
/-- `𝔞^♯(N)` -/
noncomputable def ashN (I : Inputs) (N : ℝ) : ℝ := (((cA I) * fLk (Real.log N)) + (a1n (n0v I)))
/-- `𝔩^♯(N)` -/
noncomputable def lshN (I : Inputs) (N : ℝ) : ℝ :=
  (((n1 * fLsh (Real.log N)) + n1) + ((n0v I) / (Real.exp 1)))
/-- `J_Z^♯(N)` -/
noncomputable def JZN (I : Inputs) (N : ℝ) : ℝ :=
  (((((((2 : ℝ) * (lam ^ 2)) * (N ^ 2)) / Real.pi) * (c8bP 10000)) * ((1 : ℝ) + fLk (Real.log N))) *
    (((ashN I N) + ((sqpi * (lshN I N)) * (Real.sqrt (fAsh (Real.log N))))) ^ 2))
/-- `𝔥_Q^♯(N)` -/
noncomputable def hQN (I : Inputs) (N : ℝ) : ℝ :=
  (((((Rsh I (fLk (Real.log N))) + fll (Real.log N)) + (Real.pi / (2 : ℝ))) +
    (((Real.sqrt w) / xq N) * (Jsh (fLk (Real.log N) + aJ) (fPsh (Real.log N))))) +
    ((2 : ℝ) * fTh (Real.log N)))
/-- `J_H^♯(N)` -/
noncomputable def JHN (I : Inputs) (N : ℝ) : ℝ :=
  (((((lam * N) / (2 : ℝ)) * (c8bP 10000)) * ((1 : ℝ) + fLk (Real.log N))) * ((hQN I N) ^ 2))
/-- `B₁^♯(N)` -/
noncomputable def B1N (N : ℝ) : ℝ :=
  (((((4 : ℝ) * cTg) / ((kapm ^ 2) * N)) * ((lam * N) ^ 3)) * (((Real.exp (-2)) *
    (flm (Real.log N) ^ 3)) + (((15 / 8 : ℝ) * (flm (Real.log N) ^ 2)) * (flm (Real.log N) + (3 : ℝ)))))
/-- `B₂^♯(N)` -/
noncomputable def B2N (N : ℝ) : ℝ :=
  ((((((2 : ℝ) * cTg) * (kap ^ 4)) * (N ^ 2)) / (Real.pi ^ 5)) * (((((14 : ℝ) *
    (fln (Real.log N) ^ 3)) + ((12 : ℝ) * (fln (Real.log N) ^ 2))) + ((24 : ℝ) * fln (Real.log N))) +
    (24 : ℝ)))
/-- `N^{5/4} L^{3/2}` -/
noncomputable def denN (N : ℝ) : ℝ := (((xq N ^ 5) * Real.log N) * (Real.sqrt (Real.log N)))
/-- `𝔧^♯(N)` -/
noncomputable def jN (I : Inputs) (N : ℝ) : ℝ :=
  ((((2 : ℝ) * (Real.sqrt (JZN I N))) / denN N) + (((2 : ℝ) * (Real.sqrt (JHN I N))) / denN N))
/-- `𝔟^♯(N)` -/
noncomputable def bN (N : ℝ) : ℝ := (((Real.sqrt (B1N N)) / denN N) + ((Real.sqrt (B2N N)) / denN N))
/-- `(𝔰^♯ √𝔦^♯ + 𝔧^♯ + 𝔟^♯)²` at `N`; at `N_*` this is `K⁺_*`. -/
noncomputable def KN (I : Inputs) (N : ℝ) : ℝ :=
  (((((sN I N) * (Real.sqrt (iN I N))) + (jN I N)) + bN N) ^ 2)

/-- The copy is exact: at `N = N_*` it is `Kp` of `SharpDefs.lean`. -/
theorem KN_Nst (I : Inputs) : KN I Nst = Kp I := rfl

/-! ## The six quantities `𝒬` of (E*)(ii) -/

/-- `J_Z^♯/(N^{5/2} L³)` -/
noncomputable def QJZ (I : Inputs) (N : ℝ) : ℝ := JZN I N / (Real.sqrt N ^ 5 * Real.log N ^ 3)
/-- `J_H^♯/(N^{5/2} L³)` -/
noncomputable def QJH (I : Inputs) (N : ℝ) : ℝ := JHN I N / (Real.sqrt N ^ 5 * Real.log N ^ 3)
/-- `B₁^♯/(N^{5/2} L³)` -/
noncomputable def QB1 (N : ℝ) : ℝ := B1N N / (Real.sqrt N ^ 5 * Real.log N ^ 3)
/-- `B₂^♯/(N^{5/2} L³)` -/
noncomputable def QB2 (N : ℝ) : ℝ := B2N N / (Real.sqrt N ^ 5 * Real.log N ^ 3)

/-! ## Merged forms `M₁ … M₁₉` (§12.3; `C_4d.py` `build_Q`, `fm.merge`) -/

/-- `4 + 2/e` -/
noncomputable def f42 : ℝ := 4 + 2 / Real.exp 1

noncomputable def fM1 (L : ℝ) : ℝ := (1 / log2) * fLk L + 1
noncomputable def fM2 (L : ℝ) : ℝ := fLk L + aJ
noncomputable def fM3 (L : ℝ) : ℝ := fPa L + f42
noncomputable def fM4 (L : ℝ) : ℝ := (1 / Real.exp 1) * fPa L + 2 / Real.exp 1
noncomputable def fM5 (I : Inputs) (L : ℝ) : ℝ :=
  cZ I * fLk L + invs2pi * f42 * fM2 L + fll L + cTheta * fLk L +
    (f1 + zv I + 2 / Real.exp 1 * invs2pi + Real.pi / 2)
noncomputable def fM6 (I : Inputs) (L : ℝ) : ℝ := 3 * I.z0 * flB2 L + (I.z0 / Real.exp 1 + 4 / Real.exp 1)
noncomputable def fM7 (I : Inputs) (L : ℝ) : ℝ :=
  3 * d0 I * flB2 L + (d0 I / Real.exp 1 + 2 * Real.sqrt 2 * I.z0 / Real.exp 1 + 2 + c_e)
noncomputable def fM8 (L : ℝ) : ℝ := fLk L + 1
noncomputable def fM9 (I : Inputs) (L : ℝ) : ℝ := n1 * fEsh L + (n1 + I.n0z / Real.exp 1)
noncomputable def fM10 (I : Inputs) (L : ℝ) : ℝ := cTheta * fLk L + R1 I
noncomputable def fM11 (L : ℝ) : ℝ := (aJ + 1 / Real.exp 1) * fPsh L + (aJ * f42 + 2 / Real.exp 1)
noncomputable def fM12 (L : ℝ) : ℝ := fll L + cTheta * fLk L
noncomputable def fM13 (I : Inputs) (L : ℝ) : ℝ := cA I * fLk L + a1n (n0v I)
noncomputable def fM14 (I : Inputs) (L : ℝ) : ℝ := n1 * fLsh L + (n1 + n0v I / Real.exp 1)
noncomputable def fM15 (I : Inputs) (L : ℝ) : ℝ :=
  cZ I * fLk L + invs2pi * f42 * fM2 L + fll L + 2 * cTheta * fLk L +
    (f1 + zv I + 2 / Real.exp 1 * invs2pi + Real.pi / 2)
noncomputable def fM16 (L : ℝ) : ℝ := fPsh L + f42
noncomputable def fM17 (L : ℝ) : ℝ := (1 / Real.exp 1) * fPsh L + 2 / Real.exp 1
noncomputable def fM18 (L : ℝ) : ℝ := flm L + 3
noncomputable def fM19 (L : ℝ) : ℝ := 24 * fln L + 24

end Goldbach.Cert.Estar
