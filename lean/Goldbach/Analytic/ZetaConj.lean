/-
Faz 5, Lean round 1.4a (critic `reviews/20261127-2320-critic.md` T3): for `q = 1`, `a_𝟏(θ) = Z_𝟏(θ)`.
Mathlib (this pin) has `riemannZeta_conj : riemannZeta (conj s) = conj (riemannZeta s)`
(`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean:460`); the invariance of the multiplicity of a zero of `ζ` under
`ρ ↦ ρ̄` is `Goldbach.Analytic.analyticOrderNatAt_riemannZeta_conj` (`Analytic/ZeroSets.lean`, M2, used there for
(W2)). From these:
* `zeroMult_one_conj`: `m_{ρ̄} = m_ρ` for the character mod 1;
* `achi_one_eq_Zchi`: `a_𝟏(θ) = Z_𝟏(θ)` for every real `θ` (no hypothesis; if the series do not converge both
  `tsum`s are `0`).
-/
import Goldbach.Analytic.ZeroSums

open Complex Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-- `m_{ρ̄} = m_ρ` for the Dirichlet character mod 1 (`L(s, 𝟏) = ζ(s)`, `riemannZeta_conj`,
`analyticOrderNatAt_riemannZeta_conj`). -/
theorem zeroMult_one_conj (χ : DirichletCharacter ℂ 1) (ρ : ℂ) :
    zeroMult χ (starRingEnd ℂ ρ) = zeroMult χ ρ := by
  unfold zeroMult
  simp only [LFunction_modOne_eq, Complex.conj_re, riemannZeta_conj, map_eq_zero]
  by_cases h : 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0
  · have hρ1 : ρ ≠ 1 := fun e => by rw [e] at h; simp at h
    simp only [h, and_self, ↓reduceIte, analyticOrderNatAt_riemannZeta_conj ρ hρ1]
  · simp only [h, ↓reduceIte]

/-- **`a_𝟏(θ) = Z_𝟏(θ)`** (Lemma 6.2(2) for `q = 1`; critic 2320 T3): for the character mod 1 and every real
`θ`, `∑_ρ m_ρ w_θ(γ) = ∑_ρ m_ρ W_θ(γ)`. The zero set of `ζ` in the strip is symmetric under `ρ ↦ ρ̄` with the same
multiplicities, so `∑ m_ρ w_θ(−γ) = ∑ m_ρ w_θ(γ)`, and `W_θ(t) = (w_θ(t) + w_θ(−t))/2`. No hypothesis: if the series
do not converge, both `tsum`s are `0`. -/
theorem achi_one_eq_Zchi (χ : DirichletCharacter ℂ 1) (θ : ℝ) : achi χ θ = Zchi χ θ := by
  set a : ℂ → ℝ := fun ρ => zeroMult χ ρ * wTh θ ρ.im with ha
  set b : ℂ → ℝ := fun ρ => zeroMult χ ρ * wTh θ (-ρ.im) with hb
  let e : ℂ ≃ ℂ := ⟨starRingEnd ℂ, starRingEnd ℂ, fun z => Complex.conj_conj z, fun z => Complex.conj_conj z⟩
  have hba : b = a ∘ e := by
    funext ρ
    simp only [hb, ha, Function.comp, e, Equiv.coe_fn_mk, zeroMult_one_conj, Complex.conj_im]
  have hZ : (fun ρ => zeroMult χ ρ * WTh θ ρ.im) = fun ρ => (a ρ + b ρ) / 2 := by
    funext ρ; simp only [ha, hb, WTh_eq_avg]; ring
  have htb : ∑' ρ, b ρ = ∑' ρ, a ρ := by rw [hba]; exact e.tsum_eq a
  have ha0 : ∀ ρ, 0 ≤ a ρ := fun ρ => mul_nonneg (zeroMult_nonneg χ ρ) (wTh_nonneg θ _)
  have hb0 : ∀ ρ, 0 ≤ b ρ := fun ρ => mul_nonneg (zeroMult_nonneg χ ρ) (wTh_nonneg θ _)
  unfold achi Zchi
  rw [hZ]
  by_cases hs : Summable a
  · have hsb : Summable b := by rw [hba]; exact (e.summable_iff).2 hs
    rw [tsum_div_const, hs.tsum_add hsb, htb]
    ring
  · have hs' : ¬ Summable fun ρ => (a ρ + b ρ) / 2 := by
      intro h
      apply hs
      refine Summable.of_nonneg_of_le ha0 (fun ρ => ?_) (h.mul_left 2)
      have := hb0 ρ
      linarith
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

end

end Goldbach.Analytic
