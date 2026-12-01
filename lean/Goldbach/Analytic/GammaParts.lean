/-
Faz 5 M1. Lemma G (paper Lemma 5.3, `lem:G`; notes `lemmas_4c_part1.md` Lemma G): the forms of
parts (2) and (3) exactly as stated in the paper, derived from the pilot results G2
(`norm_Gamma_le`, `φ`-form) and G3 (`norm_Gamma_half_sq`, first identity).
-/
import Goldbach.Analytic.GammaDecay

open Complex

namespace Goldbach.Analytic

noncomputable section

/-- **Lemma G(2), paper form** — paper Lemma 5.3(2), notes Lemma G.2: for `σ > 0`, real `t` and
`0 < δ ≤ π/2`: `|Γ(σ+it)| ≤ Γ(σ) (sin δ)^{-σ} e^{-(π/2-δ)|t|}`. -/
theorem norm_Gamma_le_delta (σ t δ : ℝ) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2) :
    ‖Gamma (σ + t * I)‖ ≤
      Real.Gamma σ * (1 / Real.sin δ) ^ σ * Real.exp (-((Real.pi / 2 - δ) * |t|)) := by
  set φ0 : ℝ := Real.pi / 2 - δ with hφ0
  have hφ0nn : 0 ≤ φ0 := by rw [hφ0]; linarith
  have hφ0abs : |φ0| < Real.pi / 2 := by rw [abs_of_nonneg hφ0nn, hφ0]; linarith
  have hcos : Real.cos φ0 = Real.sin δ := by rw [hφ0, Real.cos_pi_div_two_sub]
  rcases le_total 0 t with h | h
  · have := norm_Gamma_le σ t φ0 hσ hφ0abs
    rw [hcos] at this; rwa [abs_of_nonneg h]
  · have := norm_Gamma_le σ t (-φ0) hσ (by rwa [abs_neg])
    rw [Real.cos_neg, hcos] at this
    rw [abs_of_nonpos h]
    convert this using 3; ring

/-- **Lemma G(3), second identity** — paper Lemma 5.3(3), notes Lemma G.3:
`|Γ(-1/2+iy)|² = π / ((1/4 + y²) cosh(πy))`. -/
theorem norm_Gamma_neg_half_sq (y : ℝ) :
    ‖Gamma (-1 / 2 + y * I)‖ ^ 2 = Real.pi / ((1 / 4 + y ^ 2) * Real.cosh (Real.pi * y)) := by
  set s : ℂ := -1 / 2 + y * I with hs
  have hsne : s ≠ 0 := fun h => by
    have := congrArg re h; simp [hs] at this
  have hrec : Gamma (s + 1) = s * Gamma s := Gamma_add_one s hsne
  have hs1 : s + 1 = 1 / 2 + y * I := by rw [hs]; ring
  have hhalf := norm_Gamma_half_sq y
  rw [← hs1, hrec, norm_mul, mul_pow] at hhalf
  have hsn : ‖s‖ ^ 2 = 1 / 4 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hs]; ring
  rw [hsn] at hhalf
  have hpos : 0 < 1 / 4 + y ^ 2 := by positivity
  rw [mul_comm, ← eq_div_iff hpos.ne'] at hhalf
  rw [hhalf, div_div, mul_comm (Real.cosh _)]

/-- **Lemma G(3), last clause** — paper Lemma 5.3(3), notes Lemma G.3:
`(cosh πy)^{-1} ≤ 2 e^{-π|y|}`. -/
theorem inv_cosh_le (y : ℝ) : 1 / Real.cosh (Real.pi * y) ≤ 2 * Real.exp (-(Real.pi * |y|)) := by
  have hc : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]
  rw [hc, Real.cosh_eq]
  have h1 : 0 < Real.exp (Real.pi * |y|) := Real.exp_pos _
  have h2 : 0 < Real.exp (-(Real.pi * |y|)) := Real.exp_pos _
  have hprod : Real.exp (Real.pi * |y|) * Real.exp (-(Real.pi * |y|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end

end Goldbach.Analytic
