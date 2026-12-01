/-
Faz 5 M3b, extra (critic `reviews/20261127-2320-critic.md` K1): `summable_Zchi` exposes the convergence of the
zero sum `Z_χ(θ) = ∑_ρ m_ρ W_θ(γ)` (Lemma 6.2), so that `Zchi` (a `tsum`) is never a junk value under
(D1) (`q > 1`) and (D2) (`q = 1`). No GRH. (D1) is assumed in the form `Goldbach.D1_used` (definitions.md Sürüm 1.4,
Lean round 1.4a; before: `D1_BMOR`). The proof is the first component of `Zchi_le_of_count`, used in
`Zchi_le_Zplusq` / `Zchi_one_le_ZplusZeta` only through its second component.
-/
import Goldbach.Analytic.ZeroSums

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- **Convergence of `Z_χ(θ)`** for χ primitive mod `q ≥ 1`, `|θ| < π/2`, under (D1) (`D1_used`) and (D2). -/
theorem summable_Zchi (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    Summable fun ρ => zeroMult χ ρ * WTh θ ρ.im := by
  have hθ' : |(|θ|)| < Real.pi / 2 := by rwa [abs_abs]
  rcases Nat.lt_or_ge 1 q with hq | hq
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_of_isPrimitive hχ hq
    exact (Zchi_le_of_count hχ hθ _ (fun t _ => zeroCountL_le_NplusD1 hD1 hχ hq t)
      (integrableOn_mWp_NplusD1 h3 hθ')).1
  · have h1 : q = 1 := by have := NeZero.ne q; omega
    subst h1
    exact (Zchi_le_of_count hχ hθ _ (fun t _ => zeroCountL_one_le hD2 χ t)
      (integrableOn_mWp_NplusZeta hθ')).1

end

end Goldbach.Analytic
