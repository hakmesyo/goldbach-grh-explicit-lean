/-
Faz 5 M7e. Paper §8, Proposition `prop:Kstar` without hypothesis, and the main formal statements
`TheoremA_used`, `CorollaryC_used` without the hypothesis `PropKstar_analytic`.

* `propKstar_analytic_holds : PropKstar_analytic` — Lemma `lem:sharpmaj`: `Imaj_holds` (M7d), `Jmaj_holds` (M7c),
  `Bmaj_holds` (M7b4), assembled by `propKstar_analytic_of_maj` (VarAssembly, with (X6) `propKstar_of_sharp`).
* `theoremA_used_holds : TheoremA_used` — `theoremA_used_of_propKstar propKstar_analytic_holds`. By the definition of
  `TheoremA_used` (TheoremA.lean) the only hypotheses are `GRHHyp`, `D1_used`, `D2_BW`: for every integer
  `X ≥ 4·10^18`, `E(X) ≤ (311/100)√X (log X)³` (definitions.md Sürüm 1.5; Sürüm 1.3 (geçersiz): `22/5`).
* `corollaryC_used_holds : CorollaryC_used` — the same with `BinaryGoldbachUpTo (4·10^18)`, for every `X ≥ 4`.
The same two statements, written out without the names `TheoremA_used`, `CorollaryC_used`, are
`Goldbach.Final.final_theoremA`, `Goldbach.Final.final_corollaryC` (`Goldbach/Final.lean`).
-/
import Goldbach.Analytic.VarP4a3
import Goldbach.Analytic.VarP4e3
import Goldbach.Analytic.VarP4b4
import Goldbach.Elementary.Chebyshev

namespace Goldbach.Analytic.LowOrder

/-- **Proposition `prop:Kstar` (analytic statement), proved**: `PropKstar_analytic` (GRH, D1_used, D2_BW are the hypotheses of
the statement itself). -/
theorem propKstar_analytic_holds : Goldbach.Elementary.PropKstar_analytic :=
  propKstar_analytic_of_maj Imaj_holds Jmaj_holds Bmaj_holds

/-- **Theorem A (main formal statement), proved**: `TheoremA_used`, i.e. under `GRHHyp`, `D1_used`, `D2_BW`, for every
integer `X ≥ 4·10^18`, `E(X) ≤ (311/100)·√X·(log X)³`. No `PropKstar_analytic` hypothesis. -/
theorem theoremA_used_holds : Goldbach.TheoremA_used :=
  Goldbach.Elementary.theoremA_used_of_propKstar propKstar_analytic_holds

/-- **Corollary C (main formal statement), proved**: `CorollaryC_used`, i.e. under `GRHHyp`, `D1_used`, `D2_BW` and
`BinaryGoldbachUpTo (4·10^18)`, for every integer `X ≥ 4`, `E(X) ≤ (311/100)·√X·(log X)³`. -/
theorem corollaryC_used_holds : Goldbach.CorollaryC_used :=
  Goldbach.Elementary.corollaryC_used_of_propKstar propKstar_analytic_holds

end Goldbach.Analytic.LowOrder
