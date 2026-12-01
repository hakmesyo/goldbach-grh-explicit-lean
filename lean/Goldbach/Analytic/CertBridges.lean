/-
Faz 5, small Lean round after M3 (`reviews/20261127-1915-critic.md` K2, D(d)): bridge lemmas between
the analytic objects of M3 (`Goldbach.Analytic`) and the certified constants (`Goldbach.Cert`).

* `ce_eq_c_e : Analytic.ce = Cert.c_e` (`rfl`) and `max_one_ce_eq_f1 : max 1 ce = Cert.Sharp.f1` (`rfl`);
* `Jcal_one_zero : Jcal 1 c 0 = Cert.Box.J10 c` (equality, by `simp` under the integral:
  `log(1·(t+2)) = log(t+2)`, `cosh(0·t) = 1`), and `Jcal_one_zero_Ifin : Jcal 1 c_{L11} 0 = Ifin.J10`;
* the L11 constant: `L11Hyp c` is the paper's Lemma 5.5 (`lem:L11`) with ONE constant `c` for all
  primitive χ of all moduli (critic M3 (d)); `L11_statement := L11Hyp Cert.Sharp.cL11` fixes the
  certified constant `c_{L11} = c_Λ + log π + π/2 + 76/27` (`SharpDefs.lean`). `L11_statement` is
  proved in `Analytic/L11.lean` (`Goldbach.Analytic.L11_statement_holds`, M3b); the corollaries below take it
  as a hypothesis (so that this file does not depend on `L11.lean`) and give Lemma 5.8, 5.9(2), 5.9(3)
  with the constants of the certificate (`Sharp.f1`, `Sharp.cL11`, `Box.J10`); feed them with
  `L11_statement_holds`. (D1) is assumed in the form `Goldbach.D1_used` (definitions.md Sürüm 1.4).
-/
import Goldbach.Analytic.LeftEdgeExtra
import Goldbach.Cert.Close2d

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ### `c_e` and `𝖿₁` -/

/-- `c_e` of Lemma 5.9 (Analytic) is the certified `c_e` (`Cert/Series.lean`). Definitional. -/
theorem ce_eq_c_e : ce = Goldbach.Cert.c_e := rfl

/-- `𝖿₁ = max(1, c_e)` (Analytic) is `Cert.Sharp.f1`. Definitional. -/
theorem max_one_ce_eq_f1 : max 1 ce = Goldbach.Cert.Sharp.f1 := rfl

/-! ### `𝒥₁(0)` -/

/-- `𝒥_1(0)` with constant `c` (Analytic `Jcal`) is the certified quadrature object `Box.J10 c`.
Not definitional (`log(1·(t+2))`, `cosh(0·t)` must be simplified under the integral); an equality. -/
theorem Jcal_one_zero (c : ℝ) : Jcal 1 c 0 = Goldbach.Cert.Box.J10 c := by
  unfold Jcal Goldbach.Cert.Box.J10 Goldbach.Cert.Box.jInt
  simp only [one_mul, zero_mul, Real.cosh_zero, mul_one]

/-- The same with the modulus written as the natural number `1` (as it appears in `Jcal q c ϑ`
for `q : ℕ`). -/
theorem Jcal_natOne_zero (c : ℝ) : Jcal ((1 : ℕ) : ℝ) c 0 = Goldbach.Cert.Box.J10 c := by
  rw [Nat.cast_one]; exact Jcal_one_zero c

/-- `𝒥₁(0)` with `c = c_{L11}` is the `J10` input of the final certificate (`Estar.Ifin`). -/
theorem Jcal_one_zero_Ifin :
    Jcal 1 Goldbach.Cert.Sharp.cL11 0 = Goldbach.Cert.Estar.Ifin.J10 :=
  Jcal_one_zero _

/-- `c_{L11} ≥ 0` (from the certified enclosure `Sharp.enc_cL11`). -/
theorem cL11_nonneg : 0 ≤ Goldbach.Cert.Sharp.cL11 :=
  le_trans (by norm_num) Goldbach.Cert.Sharp.enc_cL11.1

/-! ### The L11 hypothesis with one constant -/

/-- **Lemma 5.5 (`lem:L11`) as a proposition with constant `c`**: for every modulus `q ≥ 1`,
every primitive χ mod `q` and every real `t`,
`|L'/L(-1/2+it, χ)| ≤ log(q(|t|+2)) + c`. One `c` for all χ (paper form). -/
def L11Hyp (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
    ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) / LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤
      Real.log (q * (|t| + 2)) + c

/-- Lemma 5.5 with the certified constant `c_{L11} = c_Λ + log π + π/2 + 76/27`
(`Cert.Sharp.cL11`). Proved in Lean: `Goldbach.Analytic.L11_statement_holds` (`Analytic/L11.lean`, M3b);
used below as a hypothesis so that this file does not import `L11.lean`. -/
def L11_statement : Prop := L11Hyp Goldbach.Cert.Sharp.cL11

variable {q : ℕ} [NeZero q]

/-- `L11Hyp c` gives the per-character hypothesis `hL11` of the M3 lemmas. -/
theorem L11Hyp.apply {c : ℝ} (h : L11Hyp c) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) / LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤
      Real.log (q * (|t| + 2)) + c :=
  h q χ hχ

/-- **Lemma 5.8 with the certified constant**, conditional on `L11_statement`. -/
theorem explicit_formula_of_L11_statement (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {Y : ℂ} (hYre : 0 < Y.re) :
    fchi χ Y = (if q = 1 then Y⁻¹ else 0) - ∑' ρ, zeroTerm χ Y ρ + R0 χ Y + Jfun χ Y ∧
      ‖Jfun χ Y‖ ≤ ‖Y‖ ^ (1 / 2 : ℝ) * Jcal q Goldbach.Cert.Sharp.cL11 |arg Y| :=
  explicit_formula_of_L11 hGRH hD1 hD2 hχ hYre (hL.apply hχ)

/-- **Lemma 5.9(2) with the certified constant**, conditional on `L11_statement`. -/
theorem R0_one_eq_of_L11_statement (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    R0 χ 1 = fchi χ 1 - (if q = 1 then 1 else 0) +
      ∑' ρ, (analyticOrderNatAt (LFunction χ) ρ : ℂ) * (if 0 < ρ.re ∧ ρ.re < 1 then Gamma ρ else 0) -
        Jfun χ 1 :=
  R0_one_eq_of_L11 hGRH hD1 hD2 hχ (hL.apply hχ)

/-- **Lemma 5.9(3), first inequality, with the certified constants** (`𝖿₁ = Sharp.f1`,
`c = Sharp.cL11`), conditional on `L11_statement`. -/
theorem norm_R0_one_le_cert (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖R0 χ 1‖ ≤ Goldbach.Cert.Sharp.f1 + Zchi0 χ + Jcal q Goldbach.Cert.Sharp.cL11 0 :=
  norm_R0_one_le hGRH hD1 hD2 hχ (hL.apply hχ)

/-- For `q = 1` (χ trivial, ζ): `|R₀(χ,1)| ≤ 𝖿₁ + Z_χ(0) + Box.J10 c_{L11}`, i.e. the `𝒥₁(0)` of the
certificate (`Estar.Ifin.J10`), conditional on `L11_statement`. -/
theorem norm_R0_one_le_cert_q1 (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ 1}
    (hχ : χ.IsPrimitive) :
    ‖R0 χ 1‖ ≤ Goldbach.Cert.Sharp.f1 + Zchi0 χ + Goldbach.Cert.Estar.Ifin.J10 := by
  have h := norm_R0_one_le_cert hL hGRH hD1 hD2 hχ
  rwa [Jcal_natOne_zero] at h

/-- The `𝒥_q(ϑ)` of the certified constant is nonnegative and increasing in `q` and `ϑ ∈ [0, π/2)`
(`Jcal_nonneg`, `Jcal_mono_q`, `Jcal_mono_theta` at `c = c_{L11}`). -/
theorem Jcal_cL11_props :
    (∀ ϑ : ℝ, 0 ≤ Jcal q Goldbach.Cert.Sharp.cL11 ϑ) ∧
    (∀ {ϑ₁ ϑ₂ : ℝ}, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ < Real.pi / 2 →
      Jcal q Goldbach.Cert.Sharp.cL11 ϑ₁ ≤ Jcal q Goldbach.Cert.Sharp.cL11 ϑ₂) :=
  ⟨fun ϑ => Jcal_nonneg cL11_nonneg ϑ, fun h0 h12 h2 => Jcal_mono_theta cL11_nonneg h0 h12 h2⟩

end

end Goldbach.Analytic
