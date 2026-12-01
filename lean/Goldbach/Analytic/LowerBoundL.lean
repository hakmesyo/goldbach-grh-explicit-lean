/-
Faz 5 M1 (library module; migrated from `Goldbach/Pilot/LowerBoundL.lean`, results/faz5_pilot/20261127-142242).
(EP′) of `code/notes/lemmas_4c_part3.md` §11.1: for every Dirichlet character `χ` and
`Re s ≥ 2`, `‖L(s, χ)‖ ≥ 1/ζ(2) = 6/π²`.
-/
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ZetaValues


open Complex ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

namespace Goldbach.Analytic

noncomputable section

/-- An L-series with coefficients of norm `≤ 1` is bounded by `ζ(2) = π²/6` on `Re s ≥ 2`. -/
lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have hpos : 0 < (n : ℝ) ^ (2 : ℝ) := by positivity
    calc ‖f n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right (hf n) (by positivity)
      _ ≤ 1 / (n : ℝ) ^ (2 : ℝ) := one_div_le_one_div_of_le hpos hpow
      _ = 1 / (n : ℝ) ^ 2 := by norm_cast

/-- **(EP′)** — paper Lemma B.1(d) (`lem:AS`), notes `lemmas_4c_part3.md` §11.1 (EP′). For every Dirichlet character `χ` and `Re s ≥ 2`: `‖L(s, χ)‖ ≥ 6/π² = 1/ζ(2)`. -/
theorem LFunction_norm_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    6 / Real.pi ^ 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hcoef : ∀ n, ‖(↗χ * ↗μ) n‖ ≤ 1 := by
    intro n
    simp only [Pi.mul_apply, norm_mul]
    have h1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    calc ‖χ n‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have key : ∀ x y : ℂ, x * y = 1 → ‖y‖ ≤ Real.pi ^ 2 / 6 → 6 / Real.pi ^ 2 ≤ ‖x‖ := by
    intro x y hxy hy
    have hn := congrArg norm hxy
    rw [norm_mul, norm_one] at hn
    have hy0 : 0 < ‖y‖ := by
      rcases (norm_nonneg y).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hn; exact absurd hn zero_ne_one
    have hpi : 0 < Real.pi ^ 2 := by positivity
    rw [div_le_iff₀ hpi]
    calc (6 : ℝ) = 6 * (‖x‖ * ‖y‖) := by rw [hn, mul_one]
      _ ≤ 6 * (‖x‖ * (Real.pi ^ 2 / 6)) := by gcongr
      _ = ‖x‖ * Real.pi ^ 2 := by ring
  exact key _ _ hmul (norm_LSeries_le_zeta_two _ hcoef hs)

end

end Goldbach.Analytic

