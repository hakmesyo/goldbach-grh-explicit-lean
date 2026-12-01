import Goldbach.Statement
import Goldbach.Final

/-!
# Bridge: the development proves the statements of `Goldbach.Statement`

`Goldbach.Statement` imports only Mathlib and defines `Statement.mainTheorem` (Theorem 1.1 of the paper)
and `Statement.corollary` (Corollary 1.2 of the paper) directly in terms of Mathlib. This module proves both
from the development's final theorems `Goldbach.Final.final_theoremA`, `Goldbach.Final.final_corollaryC`
and the proved implication `Goldbach.D1_BMOR_imp_D1_used : D1_BMOR → D1_used`.

The definitions of `Goldbach.Statement` agree with those of the development: `Iff.rfl` for the hypotheses
(`GRH`, `D1_BMOR`, `D2_BW`, `BinaryGoldbachUpTo`), and an explicit proof for `E` (the two filters use different
decidability instances).
-/

namespace StatementBridge

/-- `Statement.IsSumOfTwoPrimes` is `Goldbach.IsSumOfTwoPrimes` (definitional). -/
theorem isSumOfTwoPrimes_iff (n : ℕ) : Statement.IsSumOfTwoPrimes n ↔ Goldbach.IsSumOfTwoPrimes n := Iff.rfl

/-- `Statement.GRH` is `Goldbach.GRHHyp` (definitional). -/
theorem grh_iff : Statement.GRH ↔ Goldbach.GRHHyp := Iff.rfl

/-- `Statement.D1_BMOR` is `Goldbach.D1_BMOR` (definitional). -/
theorem d1_iff : Statement.D1_BMOR ↔ Goldbach.D1_BMOR := Iff.rfl

/-- `Statement.D2_BW` is `Goldbach.D2_BW` (definitional). -/
theorem d2_iff : Statement.D2_BW ↔ Goldbach.D2_BW := Iff.rfl

/-- `Statement.BinaryGoldbachUpTo` is `Goldbach.BinaryGoldbachUpTo` (definitional). -/
theorem bg_iff (N : ℕ) : Statement.BinaryGoldbachUpTo N ↔ Goldbach.BinaryGoldbachUpTo N := Iff.rfl

/-- `Statement.E` is `Goldbach.E`: the same filter of `Finset.Icc 4 X`, with the classical decidability instance
in `Goldbach.Statement` and the bounded-search instance of `Goldbach.Basic`. -/
theorem E_eq (X : ℕ) : Statement.E X = Goldbach.E X := by
  unfold Statement.E Goldbach.E Goldbach.goldbachExceptions
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact Iff.rfl

/-- **`Statement.mainTheorem` holds** (from `Goldbach.Final.final_theoremA` and `Goldbach.D1_BMOR_imp_D1_used`). -/
theorem mainTheorem_holds : Statement.mainTheorem := by
  intro hG hD1 hD2 X hX
  rw [E_eq]
  exact Goldbach.Final.final_theoremA (grh_iff.mp hG) (Goldbach.D1_BMOR_imp_D1_used (d1_iff.mp hD1))
    (d2_iff.mp hD2) X hX

/-- **`Statement.corollary` holds** (from `Goldbach.Final.final_corollaryC` and `Goldbach.D1_BMOR_imp_D1_used`). -/
theorem corollary_holds : Statement.corollary := by
  intro hG hD1 hD2 hBG X hX
  rw [E_eq]
  exact Goldbach.Final.final_corollaryC (grh_iff.mp hG) (Goldbach.D1_BMOR_imp_D1_used (d1_iff.mp hD1))
    (d2_iff.mp hD2) ((bg_iff _).mp hBG) X hX

end StatementBridge
