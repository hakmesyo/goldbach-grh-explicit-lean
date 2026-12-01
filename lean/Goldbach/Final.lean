/-
# Final statements (faz5_M8pre)

The two main results of the development, with their statements written out explicitly (no statement-level
definition such as `TheoremA_used` is used; the only project definitions in the statements are the hypotheses
`GRHHyp`, `D1_used`, `D2_BW`, `BinaryGoldbachUpTo` (`Goldbach/Hypotheses.lean`, `Goldbach/Basic.lean`) and the
counting function `E` (`Goldbach/Basic.lean`)). The proofs are `theoremA_used_holds` and `corollaryC_used_holds`
(`Goldbach/Analytic/Montage.lean`); the kernel checks that the explicit statements are those proved there.

* `final_theoremA` (paper Theorem `thm:main`, integer `X`): under GRH (`GRHHyp`) and the named hypotheses
  `D1_used` ([BMOR, Thm 1.1] in the form used, implied by `D1_BMOR`) and `D2_BW` ([BW, Thm 1.1, second estimate]),
  `E(X) ≤ (22/5)·√X·(log X)³` for every integer `X ≥ 4·10^18`.
* `final_corollaryC` (paper Corollary `cor:all`): under the same hypotheses and `BinaryGoldbachUpTo (4·10^18)`,
  the same bound for every integer `X ≥ 4`.
-/
import Goldbach.Analytic.Montage

namespace Goldbach.Final

/-- **Theorem `thm:main` (integer `X`), explicit statement.** -/
theorem final_theoremA :
    Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW →
      ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
        (Goldbach.E X : ℝ) ≤ 22 / 5 * Real.sqrt X * (Real.log X) ^ 3 :=
  Goldbach.Analytic.LowOrder.theoremA_used_holds

/-- **Corollary `cor:all`, explicit statement.** -/
theorem final_corollaryC :
    Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW → Goldbach.BinaryGoldbachUpTo (4 * 10 ^ 18) →
      ∀ X : ℕ, 4 ≤ X →
        (Goldbach.E X : ℝ) ≤ 22 / 5 * Real.sqrt X * (Real.log X) ^ 3 :=
  Goldbach.Analytic.LowOrder.corollaryC_used_holds

end Goldbach.Final
