import Mathlib
import Goldbach.Final

/-!
# The formal statements, written directly on top of Mathlib only

This file imports **only Mathlib**. It defines, directly in terms of Mathlib, every notion that occurs in the two main
results of the paper and states them as propositions:

* `Statement.mainTheorem` — Theorem 1.1 of the paper (Section 1), in the form with the published zero-counting
  theorems [BMOR, Thm 1.1] and [BW, Thm 1.1, second estimate] (Inputs A and B of the paper, Section 2) as
  named hypotheses;
* `Statement.corollary` — Corollary 1.2 of the paper (Section 1), which in addition assumes the numerical
  verification of binary Goldbach up to `4·10^18`.

No definition here refers to the rest of the development (two doc-strings name lemmas of the development, for
information only). The module `Goldbach.StatementBridge` proves
`Statement.mainTheorem` and `Statement.corollary` from the development's theorems `Goldbach.Final.final_theoremA`
and `Goldbach.Final.final_corollaryC`. A reader who checks that the definitions below say what the paper says, and
that `Goldbach.StatementBridge` compiles with only the standard axioms, does not need to read any other file of the
development to know what has been proved.

Conventions (Mathlib): `DirichletCharacter.LFunction χ` is the Dirichlet L-function `L(s, χ)` (for modulus `1`
it is `riemannZeta`); `riemannZeta` is `ζ(s)`; `analyticOrderNatAt f ρ` is the order of the zero of `f` at `ρ`
(its multiplicity); `Real.log` is the natural logarithm; `Real.exp 1` is `e`; `Real.pi` is `π`. Decimal constants of
the sources are written as exact rationals: `1.567 = 1567/1000`, `0.22737 = 22737/100000`, `0.5 = 1/2`,
`0.11200 = 14/125`, `0.12567 = 12567/100000`, `3.77417 = 377417/100000`, `3.11 = 311/100`.
`∑ᶠ x ∈ s, f x` (Mathlib `finsum`) is the sum over `s` when the support is finite and `0` otherwise; the two zero
counts below sum over finite sets (see their doc-strings), so they are genuine counts.
-/

namespace Statement

open Complex

/-! ## GRH -/

/-- **(GRH)**, paper Section 1: for every modulus `N ≥ 1` and every Dirichlet character `χ mod N` (primitive or
not), every zero `s` of `L(s, χ)` with `0 < Re s < 1` satisfies `Re s = 1/2`. For `N = 1` this is the Riemann
hypothesis. This is equivalent to GRH for primitive characters (imprimitive ones add only zeros on `Re s = 0`). -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-! ## The Goldbach exceptional set -/

/-- `n` is a sum of two primes: `n = p₁ + p₂` with `p₁`, `p₂` prime. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

open Classical in
/-- **`E(X)`**, paper Section 1: the number of even integers `n` with `4 ≤ n ≤ X` that are not sums of two primes,
`E(X) = #{n ≤ X : n ≥ 4 even, n ≠ p₁ + p₂ for all primes p₁, p₂}`. (The finite set is filtered from the interval
`[4, X]` of natural numbers; decidability of the filter is classical.) -/
noncomputable def E (X : ℕ) : ℕ :=
  ((Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ IsSumOfTwoPrimes n)).card

/-- **The hypothesis of Corollary 1.2**: every even `n` with `4 ≤ n ≤ N` is a sum of two primes. Used with
`N = 4·10^18`, the range of the computation of Oliveira e Silva, Herzog and Pardi, Math. Comp. 83 (2014).
**Caveat:** the test was run up to `4·10^18`, but the independent double check covers only `n ≤ 4·10^17`; the range
`(4·10^17, 4·10^18]` rests on a single computation. Lean does not (and cannot) recompute it; it enters only as this
hypothesis, never as an axiom. Theorem 1.1 (`mainTheorem`) does not use it. -/
def BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → IsSumOfTwoPrimes n

/-! ## Zero counting (Inputs A and B of the paper, Section 2) -/

/-- The zeros counted by Bennett–Martin–O'Bryant–Rechnitzer: zeros `ρ = β + iγ` of `L(s, χ)` with `0 < β < 1`
and `|γ| ≤ T`. (Source, §1: "N(T,χ) for the standard counting function for zeros of L(s,χ) with 0<β<1 and
|γ|≤T".) -/
def bmorZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.LFunction χ ρ = 0}

/-- **`N(T, χ)`** of Input A: the number of zeros in `bmorZeroSet χ T`, counted with multiplicity. For a
primitive `χ` (the only case used in `D1_BMOR`) the set is finite, so `∑ᶠ` gives the genuine count; this is proved
in the development for the identical set `Goldbach.bmorZeroSet` (theorem `Goldbach.Analytic.bmorZeroSet_finite`,
module `Goldbach.Analytic.ZeroSets`). -/
noncomputable def zeroCountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bmorZeroSet χ T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

/-- The zeros counted by Bellotti–Wong: zeros `ρ = β + iγ` of `ζ(s)` with `0 < β < 1` and `0 < γ ≤ T`.
(Source: "N(T)=#{ρ∈ℂ | ζ(ρ)=0, 0<β<1, 0<γ≤T} for T>0".) -/
def bwZeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}

/-- **`N(T)`** of Input B: the number of zeros in `bwZeroSet T`, counted with multiplicity. The set is finite,
so `∑ᶠ` gives the genuine count; this is proved in the development for the identical set `Goldbach.bwZeroSet`
(theorem `Goldbach.Analytic.bwZeroSet_finite`, module `Goldbach.Analytic.ZeroSets`). -/
noncomputable def zeroCountZeta (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bwZeroSet T, analyticOrderNatAt riemannZeta ρ

/-- `ℓ = log(q(T+2)/(2π))` of Input A. -/
noncomputable def bmorEll (q : ℕ) (T : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))

/-- **Input A** of the paper (Section 2) = [BMOR, Thm 1.1] (M. A. Bennett, G. Martin, K. O'Bryant,
A. Rechnitzer, Math. Comp. 90 (2021) 1455–1482; arXiv:2005.02989v1), for primitive characters.
Restricted to primitive characters; hence implied by [BMOR, Thm 1.1]. Source statement:
"Let χ be a character with conductor q>1 and let T≥5/7. Set ℓ := log(q(T+2)/(2π)). If ℓ≤1.567, then N(T,χ)=0.
If ℓ>1.567, then |N(T,χ) − ((T/π) log(qT/(2πe)) − χ(−1)/4)| ≤ 0.22737ℓ + 2 log(1+ℓ) − 0.5."
A primitive character of modulus `q` has conductor `q`. The absolute value is the complex norm (`χ(−1) = ±1`). -/
def D1_BMOR : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      (bmorEll q T ≤ 1567 / 1000 → zeroCountL χ T = 0) ∧
      (1567 / 1000 < bmorEll q T →
        ‖((zeroCountL χ T : ℝ) : ℂ) -
            ((((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) : ℝ) : ℂ)
              - χ (-1) / 4)‖
          ≤ 22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2)

/-- **Input B** of the paper (Section 2) = [BW, Thm 1.1, second estimate] (C. Bellotti, P.-J. Wong,
Math. Comp., DOI 10.1090/mcom/4133; arXiv:2412.15470v2): "For every T≥e, … |N(T) − (T/2π) log(T/(2πe))| ≤
0.11200 log T + 0.12567 log log T + 3.77417". -/
def D2_BW : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    |(zeroCountZeta T : ℝ) - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ 14 / 125 * Real.log T + 12567 / 100000 * Real.log (Real.log T) + 377417 / 100000

/-! ## The two main statements -/

/-- **Theorem 1.1** (paper Section 1). Assume (GRH) and the published zero-counting theorems,
Inputs A and B of the paper (`D1_BMOR`, `D2_BW`). Then for every integer `X ≥ 4·10^18`,
`E(X) ≤ 3.11 · X^{1/2} · (log X)^3`. -/
def mainTheorem : Prop :=
  GRH → D1_BMOR → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

/-- **Corollary 1.2** (paper Section 1). Under the hypotheses of `mainTheorem` and the hypothesis that every
even `n` with `4 ≤ n ≤ 4·10^18` is a sum of two primes, `E(X) ≤ 3.11 · X^{1/2} · (log X)^3` for every integer
`X ≥ 4`. -/
def corollary : Prop :=
  GRH → D1_BMOR → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

end Statement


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
