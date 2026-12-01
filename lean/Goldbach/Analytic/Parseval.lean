/-
Faz 5 M1 (library module; migrated from `Goldbach/Pilot/Parseval.lean`, results/faz5_pilot/20261127-142242).
Finite Parseval identity (P1 of `lemmas_4b`, finite form):
`∫_0^1 |∑_{n<N} a_n e(nα)|² dα = ∑_{n<N} |a_n|²`, `e(x) = exp(2πix)`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


open Complex Finset intervalIntegral

namespace Goldbach.Analytic

noncomputable section

/-- `e(x) = exp(2πix)`. -/
def eAdd (x : ℝ) : ℂ := exp (2 * Real.pi * I * x)

/-- Orthogonality: `∫_0^1 e(kα) dα = [k = 0]` for `k ∈ ℤ`. -/
lemma integral_eAdd_int (k : ℤ) :
    ∫ α : ℝ in (0 : ℝ)..1, exp ((2 * Real.pi * I * k) * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show (2 * Real.pi * I * k : ℂ) = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

/-- **Finite Parseval** (finite form of the Parseval step in paper Lemma 4.1 (`lem:P1`), notes `lemmas_4b` P1). -/
theorem integral_norm_sq_expSum (a : ℕ → ℂ) (N : ℕ) :
    ∫ α : ℝ in (0 : ℝ)..1, ‖∑ n ∈ range N, a n * eAdd (n * α)‖ ^ 2 =
      ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  apply ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  -- `|S|² = S · conj S` expanded as a double sum
  have hexp : ∀ α : ℝ, ((‖∑ n ∈ range N, a n * eAdd (n * α)‖ : ℝ) : ℂ) ^ 2 =
      ∑ n ∈ range N, ∑ m ∈ range N,
        a n * (starRingEnd ℂ) (a m) * exp ((2 * Real.pi * I * ((n : ℤ) - (m : ℤ) : ℤ)) * α) := by
    intro α
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    have hc : (starRingEnd ℂ) (2 * Real.pi * I * ((m * α : ℝ) : ℂ)) =
        -(2 * Real.pi * I * ((m * α : ℝ) : ℂ)) := by
      rw [map_mul, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I, map_ofNat]; ring
    simp only [eAdd]
    rw [map_mul, ← exp_conj, hc]
    have : exp (2 * Real.pi * I * ((n * α : ℝ) : ℂ)) * exp (-(2 * Real.pi * I * ((m * α : ℝ) : ℂ)))
        = exp ((2 * Real.pi * I * ((n : ℤ) - (m : ℤ) : ℤ)) * α) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hexp]
  have hint : ∀ n m : ℕ, IntervalIntegrable (fun α : ℝ =>
      a n * (starRingEnd ℂ) (a m) * exp ((2 * Real.pi * I * ((n : ℤ) - (m : ℤ) : ℤ)) * α))
      MeasureTheory.volume 0 1 := fun n m => by
    apply Continuous.intervalIntegrable; fun_prop
  rw [integral_finsetSum fun n _ => ?_]
  · refine (sum_congr rfl fun n hn => ?_).trans rfl
    rw [integral_finsetSum fun m _ => hint n m]
    simp_rw [intervalIntegral.integral_const_mul, integral_eAdd_int]
    simp only [mul_ite, mul_one, mul_zero, sub_eq_zero, Nat.cast_inj]
    rw [sum_ite_eq]; simp only [hn, ↓reduceIte]; rw [Complex.mul_conj']
  · apply Continuous.intervalIntegrable; fun_prop

end

end Goldbach.Analytic

