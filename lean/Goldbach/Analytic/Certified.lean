/-
Faz 5, Lean round 1.4a (critic `reviews/20261128-0010-critic.md` K5): unconditional wrappers.
Every final M3/M4 statement that takes `hL : L11_statement` (`Analytic/CertBridges.lean`,
`Analytic/ZeroSums.lean`) is restated here with `L11_statement` discharged by
`Goldbach.Analytic.L11_statement_holds` (`Analytic/L11.lean`, M3b). The `…_certified` statements have
the hypotheses `GRHHyp`, `D1_used`, `D2_BW` (and the per-statement analytic side conditions) only; no
`L11_statement`, no `D1_BMOR`. The conclusions are literally those of the conditional versions.
-/
import Goldbach.Analytic.L11
import Goldbach.Analytic.ZeroSums

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- **Lemma 5.8 with the certified constant**, unconditional in L11 (`explicit_formula_of_L11_statement`
fed with `L11_statement_holds`). -/
theorem explicit_formula_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {Y : ℂ} (hYre : 0 < Y.re) :
    fchi χ Y = (if q = 1 then Y⁻¹ else 0) - ∑' ρ, zeroTerm χ Y ρ + R0 χ Y + Jfun χ Y ∧
      ‖Jfun χ Y‖ ≤ ‖Y‖ ^ (1 / 2 : ℝ) * Jcal q Goldbach.Cert.Sharp.cL11 |arg Y| :=
  explicit_formula_of_L11_statement L11_statement_holds hGRH hD1 hD2 hχ hYre

/-- **Lemma 5.9(2) with the certified constant**, unconditional in L11. -/
theorem R0_one_eq_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    R0 χ 1 = fchi χ 1 - (if q = 1 then 1 else 0) +
      ∑' ρ, (analyticOrderNatAt (LFunction χ) ρ : ℂ) * (if 0 < ρ.re ∧ ρ.re < 1 then Gamma ρ else 0) -
        Jfun χ 1 :=
  R0_one_eq_of_L11_statement L11_statement_holds hGRH hD1 hD2 hχ

/-- **Lemma 5.9(3), first inequality, with the certified constants**, unconditional in L11. -/
theorem norm_R0_one_le_cert_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖R0 χ 1‖ ≤ Goldbach.Cert.Sharp.f1 + Zchi0 χ + Jcal q Goldbach.Cert.Sharp.cL11 0 :=
  norm_R0_one_le_cert L11_statement_holds hGRH hD1 hD2 hχ

/-- `q = 1`: `|R₀(χ,1)| ≤ 𝖿₁ + Z_χ(0) + Estar.Ifin.J10`, unconditional in L11. -/
theorem norm_R0_one_le_cert_q1_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ 1}
    (hχ : χ.IsPrimitive) :
    ‖R0 χ 1‖ ≤ Goldbach.Cert.Sharp.f1 + Zchi0 χ + Goldbach.Cert.Estar.Ifin.J10 :=
  norm_R0_one_le_cert_q1 L11_statement_holds hGRH hD1 hD2 hχ

/-- **Lemma 5.9(3)**, `|R₀(χ,1)| ≤ 𝖿₁ + Ẑ_{q′}(0) + 𝒥_q(0)` (`q′ ≥ q` real), unconditional in L11. -/
theorem norm_R0_one_le_Zhat_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') :
    ‖R0 χ 1‖ ≤ Cert.Sharp.f1 + Zhat q' 0 + Jcal q Cert.Sharp.cL11 0 :=
  norm_R0_one_le_Zhat L11_statement_holds hGRH hD1 hD2 hχ hq'

/-- **Lemma 5.9(3)**, `|R₀(χ,1)| ≤ ℛ_{q′}` (`q′ ≥ q` real), unconditional in L11. -/
theorem norm_R0_one_le_Rcal_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') : ‖R0 χ 1‖ ≤ Rcal q' :=
  norm_R0_one_le_Rcal L11_statement_holds hGRH hD1 hD2 hχ hq'

/-- **Lemma 5.9(3), second bound with `ℛ_{q′}`**, unconditional in L11. -/
theorem norm_R0_le_Rcal_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') {Y : ℂ} (hYre : 0 < Y.re) :
    ‖R0 χ Y‖ ≤ Rcal q' + (ordZero χ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) :=
  norm_R0_le_Rcal L11_statement_holds hGRH hD1 hD2 hχ hq' hYre

/-- **Lemma 5.9(3) for `q = 1` with the certificate's `ℛ₁`**, unconditional in L11. -/
theorem norm_R0_one_le_R1_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) :
    ‖R0 χ 1‖ ≤ Cert.Sharp.R1 Cert.Estar.Ifin :=
  norm_R0_one_le_R1 L11_statement_holds hGRH hD1 hD2 χ

/-- **Lemma 5.9(3), second bound**, unconditional in L11. -/
theorem norm_R0_le_Zhat_certified (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') {Y : ℂ} (hYre : 0 < Y.re) :
    ‖R0 χ Y‖ ≤ (Cert.Sharp.f1 + Zhat q' 0 + Jcal q Cert.Sharp.cL11 0) +
      (ordZero χ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) :=
  norm_R0_le_Zhat L11_statement_holds hGRH hD1 hD2 hχ hq' hYre

end

end Goldbach.Analytic
